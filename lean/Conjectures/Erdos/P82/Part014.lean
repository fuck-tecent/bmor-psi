import Conjectures.Erdos.P82.Part013

section SourceTraceSelect
namespace Bounty.Regular82.Trace
noncomputable section
open Finset
open scoped Classical
variable {V W R : Type} [Fintype V] [Fintype W] [Fintype R] [Nonempty W] [Nonempty R]
    [DecidableEq W] [DecidableEq R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def part (Q : Bool → Finset V) (f : Bool → V → W × R) (r : Bool → R) (b : Bool) :=
  fiber (Q b) (f b) (r b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_sparse {G : SimpleGraph V} {Q : Bool → Finset V} {P : Finset V}
    {A : Bool → V → V → ZMod 2} {Apm : V → V → ZMod 2}
    {ordEdit : Bool → V → Prop} {sendEdit : V → Prop}
    {f : Bool → V → W × R} {g : V → W × R}
    {δ ε : ℝ} (hd : 0 ≤ δ) (he : δ ≤ 1/2) (hε : 0 < ε)
    (hq : ∀ b, (Q b).Nonempty) (hp : P.Nonempty)
    (hf : ∀ b, Flat (Q b) (f b) δ) (hg : Flat P g δ)
    (hs : Sparse G Q P A Apm ordEdit sendEdit ε)
    (good : Finset (R × R × R)) (hgood : (Fintype.card (R × R × R) : ℝ) / 2 ≤ good.card) :
    ∃ (r : Bool → R) (v : R), (r true,r false,v) ∈ good ∧
      Flat (fiber P g v) (fun y => (g y).1) (4 * δ) ∧
      Sparse G (part Q f r) (fiber P g v) A Apm ordEdit sendEdit (100 * ε) := by
  have hm : (0:ℝ) < (Q true ×ˢ Q false ×ˢ P).card := by
    exact_mod_cast ((hq true).product ((hq false).product hp)).card_pos
  have hd' : (0:ℝ) < Fintype.card (R × R × R) := by positivity
  have hb := select_budget hε he hm hd' hgood (Condition.loss_upper hs)
  obtain ⟨⟨r,s,v⟩,hr,hflat,hl⟩ :=
    choose _ _ _ _ _ _ hd he (by positivity : 0 ≤ 100 * ε) (hf true) (hf false) hg
      good (loss G A Apm ordEdit sendEdit) (fun z _ => Condition.loss_nonneg _ _ _ _ _ z) hb
  let u := fun b : Bool => if b then r else s
  refine ⟨u,v,hr,hflat,Condition.sparse_of_loss ?_ ?_ hl.le⟩
  · exact fun b => (fiber_bounds (hq b) (hf b) he (u b)).2.1
  · exact (fiber_bounds hp hg he v).2.1
end
end Bounty.Regular82.Trace
end SourceTraceSelect
section SourceTraceEdits
namespace Bounty.Regular82.Trace
noncomputable section
open Finset
open scoped Classical
variable {V I : Type} [Fintype V] [Fintype I]
    {G : SimpleGraph V} {A : V → V → ZMod 2} {ε : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem edited_le (e : I → V) (y : V) :
    (if edited G A e y then (1 : ℝ) else 0) ≤ ∑ i, Pool.error G A y (e i) := by
  have h : ∀ i ∈ (univ : Finset I), 0 ≤ Pool.error G A y (e i) :=
    fun i _ => Pool.error_nonneg _ _ _ _
  split
  · rename_i he
    obtain ⟨i,hi⟩ := he
    have hh := single_le_sum h (mem_univ i)
    simpa only [Pool.error,ite_eq_right hi] using hh
  · exact sum_nonneg h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem edited_sum {s W : Finset V} (e : I → V) (he : ∀ i, e i ∈ W)
    (h : Pool.ColLE G ↑s ↑W A ε) :
    (∑ x ∈ s, if edited G A e x then (1:ℝ) else 0) ≤
      Fintype.card I * ε * s.card := by
  refine le_trans (sum_le_sum fun x _ => edited_le e x) ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : I, ε * s.card := by
      apply sum_le_sum
      intro i _
      simpa only [Finset.toFinset_coe, Set.ncard_coe_finset] using h (e i) (he i)
    _ = _ := by simp [mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_mono {S T : Set V} {δ : ℝ} (h : Pool.MeanLE G S T A ε)
    (he : ε ≤ δ) : Pool.MeanLE G S T A δ := by
  unfold Pool.MeanLE at *
  exact h.trans (by gcongr)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Sparse.mono {Q : Bool → Finset V} {P : Finset V} {U : Bool → V → V → ZMod 2}
    {ordEdit : Bool → V → Prop} {sendEdit : V → Prop} {δ : ℝ}
    (h : Sparse G Q P U A ordEdit sendEdit ε) (he : ε ≤ δ) :
    Sparse G Q P U A ordEdit sendEdit δ where
  ordinary b := (h.ordinary b).trans (by gcongr)
  sender := h.sender.trans (by gcongr)
  pair b := mean_mono (h.pair b) he
  mixed := mean_mono h.mixed he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sparse_initial {Q : Bool → Finset V} {P W : Finset V}
    {U B : Bool → V → V → ZMod 2} {C : V → V → ZMod 2} {δ : ℝ}
    (e : I → V) (he : ∀ i, e i ∈ W) (hδ : 0 ≤ δ) (hε : 2 * δ ≤ ε)
    (hB : ∀ b, Pool.ColLE G ↑(Q b) ↑W (B b) δ)
    (hC : Pool.ColLE G ↑P ↑W C ε)
    (hA : ∀ b, Pool.MeanLE G ↑(Q b) ↑P (U b) δ)
    (hM : Pool.MeanLE G ↑(Q true) ↑(Q false) A δ) :
    Sparse G Q P U A (fun b => edited G (B b) e) (edited G C e)
      ((Fintype.card I + 1) * ε) := by
  have hp : 0 ≤ ε := by linarith
  have ht : δ ≤ (Fintype.card I + 1) * ε := by
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card I)) hp]
  refine ⟨fun b => (edited_sum e he (hB b)).trans ?_,(edited_sum e he hC).trans ?_,
    fun b => mean_mono (hA b) ht,mean_mono hM ht⟩
  · gcongr <;> linarith
  · gcongr <;> linarith
end
end Bounty.Regular82.Trace
end SourceTraceEdits
section SourceTraceRealize
namespace Bounty.Regular82.Trace
noncomputable section
open Finset
open scoped Classical
variable {V S T : Type} [Fintype V] [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T] {q : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Realized (G : SimpleGraph V) (D : Bank.Design q S) (Q : Bool → Finset V)
    (P W : Finset V) (A : Bool → V → V → ZMod 2) (Apm : V → V → ZMod 2)
    (Q' : Bool → Finset V) (P' : Finset V) (a : Bank.Vertex S → V) (w : V → Bank.Word q)
    (oe : Bool → V → Prop) (se : V → Prop) (u : ℕ) (center γ δ η : ℝ) : Prop where
  ordinary : ∀ b, Retained (Q b) (Q' b) u
  sender : Retained P P' u
  words : ∀ r, Retained P (P'.filter fun x => w x = r) u
  sites : Sites G D Q' P' W a w oe se
  sparse : Sparse G Q' P' A Apm oe se η
  flat : Flat P' w δ
  variance : ∑ x ∈ P', squareError (edge G) P' center x ≤ 8 * γ * P'.card
variable [Fintype Stamp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Frequent (S T : Type) [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] :=
  (Fintype.card (Receipt S T × Receipt S T × Receipt S T) : ℝ) / 2 ≤
    ((univ.filter (Hits (I:=S) (T:=T) blank)).card : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem realize {G : SimpleGraph V} (D : Bank.Design q S)
    {Q : Bool → Finset V} {P W : Finset V}
    {A B : Bool → V → V → ZMod 2} {Apm C : V → V → ZMod 2}
    {n : ℕ} {ρ σ size₀ γ thin op err d size K ε δ η p v : ℝ}
    (hb : TuningB n (Fintype.card (Index q S T)) ρ σ size₀ γ thin op err d size K ε δ η)
    (hfreq : Frequent S T)
    (hQ : ∀ b, (Q b).Nonempty) (hP : P.Nonempty)
    (hv : ∑ x ∈ P, squareError (edge G) P p x = P.card * v)
    (hvar : v ≤ 2 * γ) (herr : 0 < err)
    (e : Index q S T ↪ V) (he : ∀ i, e i ∈ W)
    (hG : ∀ i j, (expanded D T).Adj i j ↔ G.Adj (e i) (e j))
    (h : Traced G Q P B C e d p v)
    (hs : Sparse G Q P A Apm (fun b => edited G (B b) e) (edited G C e)
      ((Fintype.card (Index q S T) + 1) * err)) :
    ∃ (Q' : Bool → Finset V) (P' : Finset V) (a : Bank.Vertex S → V) (w : V → Bank.Word q)
      (oe : Bool → V → Prop) (se : V → Prop),
      Realized G D Q P W A Apm Q' P' a w oe se (Fintype.card (Index q S T)) p γ δ η := by
  let _ : Nonempty (Receipt S T) := ⟨fun _ _ => blank⟩
  let _ : DecidableEq (Receipt S T) := Classical.typeDecidableEq _
  let f := fun b => report (B b) e (target q S T b)
  let g := report C e (sender D T)
  let Δ := 2 ^ Fintype.card (Index q S T) * d
  have hd : 0 ≤ Δ := mul_nonneg (by positivity) hb.positive.le
  have hf (b : Bool) : Flat (Q b) (f b) Δ :=
    (h.ordinary b).equiv (encode (target q S T b))
  have hg : Flat P g Δ := h.sender.equiv (encode (sender D T))
  let good := univ.filter (Hits (I:=S) (T:=T) blank)
  obtain ⟨r,t,hgood,hflat,hsmall⟩ := choose_sparse hd hb.flat (by positivity)
    hQ hP hf hg hs good hfreq
  let Q' := part Q f r
  let P' := fiber P g t
  have hit : Hits blank (r true,r false,t) := (mem_filter.mp hgood).2
  obtain ⟨a,ha⟩ := sites_of_hits G D Q' P' W B C e he hG r t
    (fun _ _ hx => (mem_filter.mp hx).2) (fun _ hx => (mem_filter.mp hx).2) hit
  have hc := retained (encode (sender D T)) hP hg hb.flat t
  refine ⟨Q',P',a,fun y => (g y).1,fun b => edited G (B b) e,edited G C e,?_,hc,?_,ha,
    hsmall.mono hb.edits,hflat.mono hb.words,?_⟩
  · exact fun b => retained (encode (target q S T b)) (hQ b) (hf b) hb.flat (r b)
  · exact retained_word (encode (sender D T)) hP hg hb.flat t
  · exact conditional_error (encode (sender D T)) t hb.positive hv hvar h.row h.matrix
      hb.first hb.second hc
end
end Bounty.Regular82.Trace
end SourceTraceRealize
section SourcePairMod
namespace Bounty.Regular82.Pairing
open Finset Real
open scoped Classical
noncomputable section
variable {m d : ℕ} [NeZero m]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def dotChar (x y : Fin d → ZMod m) : ℂ := ZMod.stdAddChar (∑ i, x i * y i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem std_norm (z : ZMod m) : ‖ZMod.stdAddChar z‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dotChar_bichar (m d : ℕ) [NeZero m] : Bichar (dotChar (m := m) (d := d)) := by
  constructor
  · exact fun x y => std_norm _
  · intro x u y
    simp only [dotChar, Pi.add_apply, add_mul, sum_add_distrib, AddChar.map_add_eq_mul]
  · intro x y v
    simp only [dotChar, Pi.add_apply, mul_add, sum_add_distrib, AddChar.map_add_eq_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dotChar_separates (m d : ℕ) [NeZero m] : Separates (dotChar (m := m) (d := d)) := by
  intro y hy
  funext i
  apply ZMod.injective_stdAddChar
  have h := hy (fun j => if i = j then 1 else 0)
  simpa [dotChar, ite_mul, AddChar.map_zero_eq_one] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rotate (m : ℕ) : ℂ := Complex.exp (((-(π / m) : ℝ) : ℂ) * Complex.I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rotate_norm (m : ℕ) : ‖rotate m‖ = 1 := Complex.norm_exp_ofReal_mul_I _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem std_one (m : ℕ) [NeZero m] :
    ZMod.stdAddChar (1 : ZMod m) = Complex.exp (2 * π * Complex.I / m) := by
  simpa using ZMod.stdAddChar_coe (N := m) 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rotate_re (z : ZMod m) (hz : z = 0 ∨ z = 1) :
    (rotate m * ZMod.stdAddChar z).re = cos (π / m) := by
  rcases hz with rfl | rfl
  · rw [AddChar.map_zero_eq_one, mul_one, rotate, Complex.exp_ofReal_mul_I_re, cos_neg]
  rw [std_one, rotate, ← Complex.exp_add]
  have e : (((-(π / m) : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I / m) =
      (((π / m : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [e, Complex.exp_ofReal_mul_I_re]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cos_pos {m : ℕ} (hm : 3 ≤ m) : 0 < cos (π / m) := by
  have h : 2 < (m : ℝ) := by exact_mod_cast hm
  exact cos_pos_of_mem_Ioo ⟨by have := pi_pos; linarith [show 0 < π / m by positivity],
    div_lt_div_of_pos_left pi_pos (by norm_num) h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem std_sign (z : ZMod 2) : ZMod.stdAddChar z = if z = 0 then 1 else -1 := by
  have h : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases h z with rfl | rfl
  · simp [AddChar.map_zero_eq_one]
  rw [std_one, ite_eq_right one_ne_zero, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_sign {V : Type} {S T : Set V} {A : V → V → ZMod 2} {r : ℝ}
    (hr : Pool.RankLE S T A r) :
    ∃ d : ℕ, (d : ℝ) ≤ r ∧ ∃ f g : V → Fin d → ZMod 2,
      ∀ x ∈ S, ∀ y ∈ T, (Pool.sign A x y : ℂ) = dotChar (f x) (g y) := by
  obtain ⟨d, hd, f, g, he⟩ := hr
  refine ⟨d, hd, f, g, fun x hx y hy => ?_⟩
  rw [dotChar, ← he x hx y hy, std_sign, Pool.sign]
  split <;> simp
end
end Bounty.Regular82.Pairing
end SourcePairMod
section SourcePairTrace
namespace Bounty.Regular82.Pairing
open Finset Real
open scoped Classical
noncomputable section
variable {V : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def signDot {d : ℕ} (x y : Fin d → ZMod 2) : ℝ :=
  if ∑ i, x i * y i = 0 then 1 else -1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem signDot_unit {d : ℕ} (x y : Fin d → ZMod 2) :
    signDot x y = 1 ∨ signDot x y = -1 := by
  unfold signDot
  split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem signDot_complex {d : ℕ} (x y : Fin d → ZMod 2) :
    (signDot x y : ℂ) = dotChar x y := by
  rw [dotChar, std_sign, signDot]
  split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem signDot_add {d : ℕ} (x y z : Fin d → ZMod 2) :
    signDot x (y + z) = signDot x y * signDot x z := by
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_mul, signDot_complex, signDot_complex, signDot_complex]
  exact (dotChar_bichar 2 d).right _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_two_spaces (d : Bool → ℕ) {r : ℝ} (hd : ∀ u, (d u : ℝ) ≤ r) :
    log (Nat.card ((u : Bool) → Fin (d u) → ZMod 2)) ≤ 2 * r * log 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.prod_bool]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_add, Nat.cast_pow,
    Nat.cast_ofNat, log_pow, Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (by linarith [hd true, hd false]) (log_nonneg (by norm_num))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trace_signs [Fintype V] {Q : Bool → Finset V} {P : Finset V} {A : Bool → V → V → ZMod 2} {r : ℝ}
    (hr : ∀ u, Pool.RankLE ↑(Q u) ↑P (A u) r) :
    ∃ (F : Type) (_ : Fintype F) (_ : AddCommGroup F), (∀ x : F, 2 • x = 0) ∧
      log (Nat.card F) ≤ 2 * r * log 2 ∧
      ∃ p : V → F, ∀ (H : AddSubgroup F) (a : F),
        ∃ (b : Bool → V → ℝ) (χ : Bool → V → H → ℝ),
          Trace.Signs Q (Trace.slice P p H a) A (Trace.translate p H a) b χ := by
  unfold Pool.RankLE at hr
  choose d hd e using hr
  choose f g hfg using e
  let F := (u : Bool) → Fin (d u) → ZMod 2
  let p (y : V) : F := fun u => g u y
  have hm (x : F) : (2 : ℕ) • x = 0 := by
    funext u i
    change (2 : ℕ) • (x u i) = 0
    have h2 : ∀ v : ZMod 2, (2 : ℕ) • v = 0 := by decide
    exact h2 (x u i)
  refine ⟨F, inferInstance, inferInstance, hm, log_two_spaces d hd, p, ?_⟩
  intro H a
  let b := fun u x => signDot (f u x) (a u)
  let χ := fun u x (s : H) => signDot (f u x) (s.val u)
  refine ⟨b, χ, fun _ _ => signDot_unit _ _, fun _ _ _ => signDot_unit _ _,
    fun _ _ _ _ => signDot_add _ _ _, ?_⟩
  intro u x hx y hy
  have hp : y ∈ P := (mem_filter.mp hy).1
  have he : a + (Trace.translate p H a y : F) = p y := by
    rw [Trace.translate_val hy]
    abel
  change Pool.sign (A u) x y =
    signDot (f u x) (a u) * signDot (f u x) ((Trace.translate p H a y).val u)
  have he' : a u + (Trace.translate p H a y).val u = p y u := congrFun he u
  rw [← signDot_add, he', Pool.sign, hfg u x hx y hp]
  rfl
variable [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trace_capped_signs {Q : Bool → Finset V} {P : Finset V}
    {A : Bool → V → V → ZMod 2} {r l : ℝ}
    (hr : ∀ u, Pool.RankLE ↑(Q u) ↑P (A u) r) (hP : P.Nonempty) (hl : 0 ≤ l) :
    ∃ (F : Type) (_ : Fintype F) (_ : AddCommGroup F), (∀ x : F, 2 • x = 0) ∧
      log (Nat.card F) ≤ 2 * r * log 2 ∧
      ∃ T ⊆ P, T.Nonempty ∧ (P.card : ℝ) * exp (-l * (2 * r * log 2)) ≤ T.card ∧
        ∃ (p : V → F) (b : Bool → V → ℝ) (χ : Bool → V → F → ℝ),
          Ent.Cap (Ent.push (Trace.uniform T) p) l ∧ Trace.Signs Q T A p b χ := by
  obtain ⟨F, hF, hG, hm, hR, p, hp⟩ := trace_signs hr
  obtain ⟨H, a, hT, hsize, hc⟩ := Trace.affine_restriction P hP p hl
  obtain ⟨b, χ, hχ⟩ := hp H a
  refine ⟨H, inferInstance, inferInstance, ?_, ?_, Trace.slice P p H a, Finset.filter_subset _ _,
    hT, ?_, Trace.translate p H a, b, χ, hc, hχ⟩
  · intro x
    exact Subtype.ext (hm x.val)
  · have hle : Nat.card H ≤ Nat.card F := Nat.card_le_card_of_injective
      (fun x : H => (x : F)) Subtype.val_injective
    exact (log_le_log (by exact_mod_cast (Nat.card_pos (α := H))) (by exact_mod_cast hle)).trans hR
  · refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)) hsize
    exact mul_le_mul_of_nonpos_left hR (neg_nonpos.mpr hl)
end
end Bounty.Regular82.Pairing
end SourcePairTrace
section SourcePoolTrace
namespace Bounty.Regular82.Pool
open Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S T R : Set V}
  {A B : Bool → V → V → ZMod 2} {Apm C : V → V → ZMod 2}
  {ε δ η δ' size rank : ℝ} {Q : Bool → Finset V} {P W : Finset V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Oriented (G : SimpleGraph V) (R : Set V) (size rank ε δ : ℝ)
    (Q : Bool → Finset V) (P W : Finset V) (A B : Bool → V → V → ZMod 2)
    (Apm C : V → V → ZMod 2) : Prop where
  subQ : ∀ b, (Q b : Set V) ⊆ R
  subP : (P : Set V) ⊆ R
  subW : (W : Set V) ⊆ R
  sizeQ : ∀ b, size ≤ ((Q b).card : ℝ)
  sizeP : size ≤ (P.card : ℝ)
  sizeW : size ≤ (W.card : ℝ)
  disQ : Disjoint (Q true) (Q false)
  disQP : ∀ b, Disjoint (Q b) P
  disQW : ∀ b, Disjoint (Q b) W
  disPW : Disjoint P W
  rankA : ∀ b, RankLE ↑(Q b) ↑P (A b) rank
  normA : ∀ b, NormLE ↑(Q b) ↑P (sign (A b)) ε
  normB : ∀ b, NormLE ↑(Q b) ↑W (sign (B b)) ε
  normPM : NormLE ↑(Q true) ↑(Q false) (sign Apm) ε
  normC : NormLE ↑P ↑W (sign C) ε
  colA : ∀ b, ColLE G ↑(Q b) ↑P (A b) δ
  colB : ∀ b, ColLE G ↑(Q b) ↑W (B b) δ
  meanPM : MeanLE G ↑(Q true) ↑(Q false) Apm δ
  rowC : RowLE G ↑P ↑W C δ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_finite (h : Four G R size rank ε δ) :
    ∃ (Q : Bool → Finset V) (P W : Finset V) (A B : Bool → V → V → ZMod 2)
      (Apm C : V → V → ZMod 2), Oriented G R size rank ε δ Q P W A B Apm C := by
  obtain ⟨q,hq,hs,hd,hp⟩ := h
  let i : Bool → Fin 4 := fun b => if b then 0 else 1
  have h₂ : ∀ b, i b < 2 := by intro b; cases b <;> simp [i]
  have h₃ : ∀ b, i b < 3 := by intro b; cases b <;> simp [i]
  obtain ⟨Apm,_,hPM,_,hcPM⟩ := hp (i true) (i false) (by simp [i])
  obtain ⟨C,_,hC,hrC,_⟩ := hp 2 3 (by decide)
  have hA := fun b => hp (i b) 2 (h₂ b)
  have hB := fun b => hp (i b) 3 (h₃ b)
  unfold Crossing at hA hB
  choose A hrA hnA _hrA hcA using hA
  choose B _hrB hnB _hrB' hcB using hB
  refine ⟨fun b => (q (i b)).toFinset,(q 2).toFinset,(q 3).toFinset,A,B,Apm,C,?_⟩
  constructor
  · intro b; simpa only [Set.coe_toFinset] using hq (i b)
  · simpa only [Set.coe_toFinset] using hq 2
  · simpa only [Set.coe_toFinset] using hq 3
  · intro b; simpa only [← Set.ncard_eq_toFinset_card'] using hs (i b)
  · simpa only [← Set.ncard_eq_toFinset_card'] using hs 2
  · simpa only [← Set.ncard_eq_toFinset_card'] using hs 3
  · exact Set.disjoint_toFinset.mpr (hd (show i true ≠ i false by simp [i]))
  · exact fun b => Set.disjoint_toFinset.mpr (hd (h₂ b).ne)
  · exact fun b => Set.disjoint_toFinset.mpr (hd (h₃ b).ne)
  · exact Set.disjoint_toFinset.mpr (hd (show (2 : Fin 4) ≠ 3 by decide))
  · simpa only [Set.coe_toFinset] using hrA
  · simpa only [Set.coe_toFinset] using hnA
  · simpa only [Set.coe_toFinset] using hnB
  · simpa only [Set.coe_toFinset] using hPM
  · simpa only [Set.coe_toFinset] using hC
  · simpa only [Set.coe_toFinset] using hcA
  · simpa only [Set.coe_toFinset] using hcB
  · simpa only [Set.coe_toFinset] using hcPM.mean (Set.Subset.refl _)
  · simpa only [Set.coe_toFinset] using hrC
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem RowLE.mean (h : RowLE G S T C δ) {S' : Set V} (hs : S' ⊆ S) :
    MeanLE G S' T C δ := by
  unfold MeanLE
  calc
    _ ≤ ∑ _x ∈ S'.toFinset, δ * T.ncard :=
      Finset.sum_le_sum fun x hx => h x (hs (Set.mem_toFinset.mp hx))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card']; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rescale {x u y v : ℝ}
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hy : 0 ≤ y) (hv : 0 ≤ v)
    (hε : 0 ≤ ε) (hc : ε * √(2 * x) ≤ η * √u) (hyv : y ≤ 2*v) :
    ε * √(x * y) ≤ η * √(u * v) := by
  calc
    _ ≤ ε * √(x * (2*v)) := by gcongr
    _ = ε * √(2*x) * √v := by
      rw [← mul_assoc, mul_comm x 2,Real.sqrt_mul (by positivity),mul_assoc]
    _ ≤ η * √u * √v := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hu,mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Oriented.trim (h : Oriented G R size rank ε δ Q P W A B Apm C)
    {P₀ : Finset V} (hP : P₀ ⊆ P) (hpos : 0 < P₀.card) (hδ' : 0 < δ')
    (hδ : 2*δ ≤ δ') (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hc : ε * √(2 * (P.card:ℝ)) ≤ η * √(P₀.card:ℝ)) :
    ∃ W' ⊆ W, W.card ≤ 2 * W'.card ∧ ColLE G ↑P₀ ↑W' C δ' ∧
      NormLE ↑P₀ ↑W' (sign C) η ∧ ∀ b, NormLE ↑(Q b) ↑P₀ (sign (A b)) η ∧
      NormLE ↑(Q b) ↑W' (sign (B b)) η ∧ MeanLE G ↑(Q b) ↑P₀ (A b) δ := by
  have hP' : (P₀ : Set V) ⊆ P := hP
  have hpos' : 0 < ((P₀ : Set V).ncard : ℝ) := by
    rw [Set.ncard_coe_finset]
    exact_mod_cast hpos
  obtain ⟨U,hU,hs,hcol⟩ := (h.rowC.mean hP').trim hpos' hδ' hδ
  have hc' : ε * √(2 * ((P : Set V).ncard:ℝ)) ≤ η * √((P₀ : Set V).ncard:ℝ) := by
    simpa only [Set.ncard_coe_finset] using hc
  have h₂ : ε * √2 ≤ η := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hpos')
    rw [mul_assoc,← Real.sqrt_mul (by norm_num)]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (ncard_mono hP') (by norm_num))) hε).trans hc'
  refine ⟨U.toFinset,?_,?_,?_⟩
  · exact Finset.coe_subset.mp (by rw [Set.coe_toFinset]; exact hU)
  · rw [Set.ncard_coe_finset] at hs
    rw [← Set.ncard_eq_toFinset_card']
    exact_mod_cast hs
  rw [Set.coe_toFinset]
  refine ⟨hcol,h.normC.restrict hP' hU (rescale (by positivity) (by positivity)
    (by positivity) (by positivity) hε hc' hs),fun b => ⟨?_,?_,(h.colA b).mean hP'⟩⟩
  · apply (h.normA b).restrict (Set.Subset.refl _) hP'
    rw [mul_comm _ ((P : Set V).ncard:ℝ),mul_comm _ ((P₀ : Set V).ncard:ℝ)]
    exact rescale (by positivity) (by positivity) (by positivity) (by positivity) hε hc'
      (by linarith [show 0 ≤ ((Q b : Set V).ncard : ℝ) by positivity])
  · apply (h.normB b).restrict (Set.Subset.refl _) hU
    apply rescale (by positivity) (by positivity) (by positivity) (by positivity) hε _ hs
    rw [Real.sqrt_mul (by norm_num),← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _)
end
end Bounty.Regular82.Pool
end SourcePoolTrace
section SourceAffinePrepare
namespace Bounty.Regular82.Trace
open Finset Real
open scoped Classical
noncomputable section
variable {V F : Type} [Fintype V] [Fintype F] [AddCommGroup F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Capped (G : SimpleGraph V) (Q : Bool → Finset V) (P W : Finset V)
    (A B : Bool → V → V → ZMod 2) (C : V → V → ZMod 2)
    (T P₀ W₀ : Finset V) (p : V → F) (b : Bool → V → ℝ) (χ : Bool → V → F → ℝ)
    (center size₀ rank η₀ l γ thin op err : ℝ) : Prop where
  subT : T ⊆ P
  subP : P₀ ⊆ T
  posP : P₀.Nonempty
  subW : W₀ ⊆ W
  sizeW : size₀ ≤ 2 * (W₀.card : ℝ)
  sizeP : size₀ ≤ thin * P₀.card
  density : (T.card : ℝ) ≤ P₀.card * exp (1 / γ)
  binary : ∀ x : F, 2 • x = 0
  order : log (Nat.card F) ≤ 2 * rank * log 2
  cap : Ent.Cap (Ent.push (uniform T) p) l
  signs : Signs Q T A p b χ
  range : center ∈ Set.Icc (0:ℝ) 1
  variance : (∑ x ∈ P₀, squareError (edge G) P₀ center x) ≤ 2 * γ * P₀.card
  colC : Pool.ColLE G ↑P₀ ↑W₀ C err
  normC : Pool.NormLE ↑P₀ ↑W₀ (Pool.sign C) op
  normA : ∀ u, Pool.NormLE ↑(Q u) ↑P₀ (Pool.sign (A u)) op
  normB : ∀ u, Pool.NormLE ↑(Q u) ↑W₀ (Pool.sign (B u)) op
  meanA : ∀ u, Pool.MeanLE G ↑(Q u) ↑P₀ (A u) η₀
variable {G : SimpleGraph V} {R : Set V} {Q : Bool → Finset V} {P W : Finset V}
  {A B : Bool → V → V → ZMod 2} {Apm C : V → V → ZMod 2}
  {size₀ rank ε₀ η₀ l γ thin op err : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TuningA.retained (ha : TuningA size₀ rank ε₀ η₀ l γ thin op err)
    {s t v : ℝ} (hv : 0 ≤ v) (hs : size₀ ≤ s)
    (ht : s * exp (-l * (2 * rank * log 2)) ≤ t)
    (ht' : t ≤ v * exp (1 / γ)) :
    size₀ ≤ thin * v ∧ 1 + γ * v ≤ 2 * γ * v ∧
      ε₀ * √(2 * s) ≤ op * √v := by
  have hthin : 0 < thin := zero_lt_one.trans_le ha.thin
  have hcost : s ≤ thin * v := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at ht
    calc
      _ ≤ t * exp (l * (2 * rank * log 2)) := ht
      _ ≤ v * exp (1/γ) * exp (l * (2 * rank * log 2)) :=
        mul_le_mul_of_nonneg_right ht' (exp_pos _).le
      _ = exp (l * (2 * rank * log 2)) * exp (1/γ) * v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha.fraction hv
  refine ⟨hs.trans hcost, ?_, ?_⟩
  · have hb := ha.variance.trans
      (mul_le_mul_of_nonneg_left (hs.trans hcost) ha.tolerance.le)
    have h₁ : 1 ≤ γ * v := by
      apply le_of_mul_le_mul_left _ hthin
      linarith
    linarith
  calc
    _ ≤ ε₀ * √(2 * (thin * v)) := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcost (by norm_num))) ha.norm
    _ = ε₀ * √(2 * thin) * √v := by
      rw [← mul_assoc 2 thin v, Real.sqrt_mul (by positivity), mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right ha.reference (Real.sqrt_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prepare_caps (h : Pool.Oriented G R size₀ rank ε₀ η₀ Q P W A B Apm C)
    (ha : TuningA size₀ rank ε₀ η₀ l γ thin op err) :
    ∃ (F : Type) (_ : Fintype F) (_ : AddCommGroup F)
      (T P₀ W₀ : Finset V) (p : V → F) (b : Bool → V → ℝ)
      (χ : Bool → V → F → ℝ) (center : ℝ),
      Capped G Q P W A B C T P₀ W₀ p b χ center size₀ rank η₀ l γ thin op err := by
  have hP : P.Nonempty := card_pos.mp (by exact_mod_cast ha.size.trans_le h.sizeP)
  obtain ⟨F, hF, hgroup, hbin, hord, T, hT, ht, hsize, p, b, χ, hc, hsign⟩ :=
    Pairing.trace_capped_signs h.rankA hP ha.cap
  obtain ⟨P₀, hsub, hpos, hden, center, hcenter, hsq⟩ := sender_subset G T ht ha.tolerance
  obtain ⟨hp, hvar, hnorm⟩ := ha.retained (Nat.cast_nonneg _) h.sizeP hsize hden
  obtain ⟨W₀, hW, hcard, hcol, hC, hh⟩ :=
    h.trim (hsub.trans hT) hpos.card_pos ha.err ha.trim ha.norm ha.op hnorm
  exact ⟨F, hF, hgroup, T, P₀, W₀, p, b, χ, center, hT, hsub, hpos, hW,
    h.sizeW.trans (by exact_mod_cast hcard), hp, hden, hbin, hord, hc, hsign, hcenter,
    hsq.trans hvar, hcol, hC, fun u => (hh u).1, fun u => (hh u).2.1, fun u => (hh u).2.2⟩
end
end Bounty.Regular82.Trace
end SourceAffinePrepare
section SourcePoolPosterior
namespace Bounty.Regular82.Trace
open Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem posterior_norm {S T S' T' : Finset V} {K : V → V → ℝ} {op cost ε : ℝ}
    (h : Pool.NormLE ↑S ↑T K op) (hs : S' ⊆ S) (ht : T' ⊆ T)
    (hop : 0 ≤ op) (hc : 0 ≤ cost)
    (hS : (S.card:ℝ) ≤ cost * S'.card) (hT : (T.card:ℝ) ≤ cost * T'.card)
    (he : op * cost ≤ ε) : Pool.NormLE ↑S' ↑T' K ε := by
  apply h.restrict (Finset.coe_subset.mpr hs) (Finset.coe_subset.mpr ht)
  simp only [Set.ncard_coe_finset]
  calc
    _ ≤ op * √((cost * S'.card) * (cost * T'.card)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (mul_le_mul hS hT (by positivity) (by positivity))) hop
    _ = op * cost * √(S'.card * (T'.card : ℝ)) := by
      rw [mul_mul_mul_comm cost,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)
end
end Bounty.Regular82.Trace
end SourcePoolPosterior
section SourceTraceAssemble
namespace Bounty.Regular82.Trace
noncomputable section
open Finset
open scoped Classical
variable {V S F T : Type} [Fintype V] [Fintype S] [Fintype F] [AddCommGroup F]
    [Fintype T] [Fintype Stamp] [DecidableEq S] [DecidableEq T] {q u n : ℕ}
    {G : SimpleGraph V} {R : Set V} {D : Bank.Design q S}
    {Q Q' : Bool → Finset V} {P P₀ P' W W₀ L : Finset V}
    {A B : Bool → V → V → ZMod 2} {Apm C : V → V → ZMod 2}
    {p : V → F} {b : Bool → V → ℝ} {χ : Bool → V → F → ℝ} {center : ℝ}
    {ρ σ size₀ rank ε₀ η₀ l γ thin op err d size K ε δ η : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finish_realization
    {a : Bank.Vertex S → V} {w : V → Bank.Word q}
    {oe : Bool → V → Prop} {se : V → Prop}
    (h : Pool.Oriented G R size₀ rank ε₀ η₀ Q P W A B Apm C)
    (ha : TuningA size₀ rank ε₀ η₀ l γ thin op err)
    (hb : TuningB n u ρ σ size₀ γ thin op err d size K ε δ η)
    (c : Capped G Q P W A B C L P₀ W₀ p b χ center size₀ rank η₀ l γ thin op err)
    (r : Realized G D Q P₀ W₀ A Apm Q' P' a w oe se u center γ δ η) :
    Prepared G R D Q' P' W₀ L A Apm a w oe se p b χ center size rank l K ε δ η (8 * γ) := by
  have hq (i) : Q' i ⊆ Q i := (r.ordinary i).sub
  have hL : P' ⊆ L := r.sender.sub.trans c.subP
  have hP : P' ⊆ P := hL.trans c.subT
  have hc := (cost_pos u).le
  refine ⟨fun i => (coe_subset.mpr (hq i)).trans (h.subQ i),
    (coe_subset.mpr hP).trans h.subP,(coe_subset.mpr c.subW).trans h.subW,
    h.disQ.mono (hq true) (hq false),fun i => (h.disQP i).mono (hq i) hP,
    fun i => (h.disQW i).mono (hq i) c.subW,h.disPW.mono hP c.subW,?_,
    hb.size_bound ha.thin c.sizeP r.sender.bound,fun i => (r.ordinary i).pos,r.sender.pos,
    ?_,?_,c.binary,c.order,?_,c.cap,hL,hb.density_bound (Nat.cast_nonneg _) c.density
      r.sender.bound,?_,r.sites,r.sparse,r.flat,c.range,r.variance⟩
  · intro i
    exact hb.size_bound ha.thin ((h.sizeQ i).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) ha.thin)) (r.ordinary i).bound
  · exact posterior_norm (h.normPM.mono ha.monotone) (hq true) (hq false) ha.op hc
      (r.ordinary true).bound (r.ordinary false).bound hb.reference
  · exact fun i => posterior_norm (c.normA i) (hq i) r.sender.sub ha.op hc
      (r.ordinary i).bound r.sender.bound hb.reference
  · exact ⟨c.signs.unit,c.signs.char,c.signs.mul,
      fun i x hx y hy => c.signs.repr i x (hq i hx) y (hL hy)⟩
  · exact fun z => ⟨(r.words z).pos,hb.density_bound (Nat.cast_nonneg _) c.density
      (r.words z).bound⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem embed_bank
    (D : Bank.Design q S) (hr : Rich.IsRich G R ρ σ)
    (h : Pool.Oriented G R size₀ rank ε₀ η₀ Q P W A B Apm C)
    (ha : TuningA size₀ rank ε₀ η₀ l γ thin op err)
    (hb : TuningB R.ncard (Fintype.card (Index q S T)) ρ σ size₀ γ thin op err d size K ε δ η)
    (hf : Frequent S T)
    (c : Capped G Q P W A B C L P₀ W₀ p b χ center size₀ rank η₀ l γ thin op err) :
    ∃ (Q' : Bool → Finset V) (P' : Finset V) (a : Bank.Vertex S → V) (w : V → Bank.Word q)
      (oe : Bool → V → Prop) (se : V → Prop),
      Realized G D Q P₀ W₀ A Apm Q' P' a w oe se (Fintype.card (Index q S T)) center γ δ η := by
  have hq (i) : (Q i).Nonempty := card_pos.mp (by exact_mod_cast ha.size.trans_le (h.sizeQ i))
  obtain ⟨v,hv,havg⟩ := variance_value G P₀ c.posP c.range
  have hv' : v ≤ 2 * γ := by
    have hp : (0:ℝ) < P₀.card := by exact_mod_cast c.posP.card_pos
    apply le_of_mul_le_mul_right _ hp
    rw [mul_comm v, ← havg]
    exact c.variance
  have hr' : Rich.IsRich G R.toFinset ρ σ := by simpa using hr
  have hw : W₀ ⊆ R.toFinset := fun _ hx => Set.mem_toFinset.mpr (h.subW (c.subW hx))
  have hroom := hb.cells W₀.card c.sizeW
  rw [Set.ncard_eq_toFinset_card'] at hroom
  obtain ⟨e,he,hG,ht⟩ := embed_traced (expanded D T) hr' hw hb.rho hb.rho' hb.positive
    c.range hv c.posP hq c.normB c.normC hroom
  have colB (i) : Pool.ColLE G ↑(Q i) ↑W₀ (B i) η₀ :=
    fun y hy => h.colB i y (c.subW hy)
  have hs := sparse_initial e he ha.edit ha.trim colB c.colC c.meanA h.meanPM
  exact realize D hb hf hq c.posP havg hv' ha.err e he hG ht hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prepare (D : Bank.Design q S) (hr : Rich.IsRich G R ρ σ)
    (h : Pool.Four G R size₀ rank ε₀ η₀)
    (ha : TuningA size₀ rank ε₀ η₀ l γ thin op err)
    (hb : TuningB R.ncard (Fintype.card (Index q S T)) ρ σ size₀ γ thin op err d size K ε δ η)
    (hf : Frequent S T) :
    CanPrepare G R D size rank l K ε δ η (8 * γ) := by
  obtain ⟨Q,P,W,A,B,Apm,C,ho⟩ := Pool.four_finite h
  obtain ⟨F,hF,hg,L,P₀,W₀,p,b,χ,center,c⟩ := prepare_caps ho ha
  obtain ⟨Q',P',a,w,oe,se,r⟩ := embed_bank D hr ho ha hb hf c
  exact ⟨F,hF,hg,Q',P',W₀,L,A,Apm,a,w,oe,se,p,b,χ,center,
    finish_realization ho ha hb c r⟩
end
end Bounty.Regular82.Trace
end SourceTraceAssemble
section SourcePrepScaleBase
namespace Bounty.Regular82.Trace
open Real Filter
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Slack (L W ρ σ ξ c : ℝ) (u : ℕ) : Prop where
  large : 1000 ≤ log L
  logW : log L ≤ W
  Lpos : 0 < L
  raw : 1 ≤ L / (log L)^4
  σbound : σ ≤ 1/4
  σcost : 2048*W ≤ σ*L
  ξcost : 128*W ≤ ξ*L
  count : (u:ℝ) ≤ c * L / (log L)^4
  split : u * (1 + |log ρ|) ≤ W
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_slack {ρ σ ξ c : ℝ} (hσ : 0 < σ) (hξ : 0 < ξ) (hσ' : σ ≤ 1/4) :
    ∀ᶠ L : ℝ in atTop, ∀ u : ℕ, (u:ℝ) ≤ c * L / (log L)^4 →
      Slack L (min (σ/2048) (ξ/128) * L) ρ σ ξ c u := by
  let r := min (σ/2048) (ξ/128)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually_ge_atTop 1000,
    tendsto_log_atTop.eventually_ge_atTop (c * (1 + |log ρ|) / r),
    (Scale.raw_tendsto 1).eventually_ge_atTop (1/r),
    (Scale.raw_tendsto 4).eventually_ge_atTop 1] with L hL hℓ hℓ' hraw hraw'
  intro u hu
  have hp : 0 < log L := by linarith
  have hcost : c * (1 + |log ρ|) ≤ (log L)^4 * r := by
    have hpow : log L ≤ (log L)^4 := le_self_pow₀ (by linarith) (by decide)
    exact (div_le_iff₀ hr).mp (hℓ'.trans hpow)
  have hlog : log L ≤ r * L := by
    rw [Scale.raw, pow_one, le_div_iff₀ hp, one_div, inv_mul_le_iff₀ hr] at hraw
    exact hraw
  refine ⟨hℓ, hlog, hL, hraw', hσ', ?_, ?_, hu, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right (min_le_left (σ/2048) (ξ/128)) hL.le]
  · linarith [mul_le_mul_of_nonneg_right (min_le_right (σ/2048) (ξ/128)) hL.le]
  · apply (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1 + |log ρ|)).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (log L)^4)]
    change c * L * (1 + |log ρ|) ≤ r * L * (log L)^4
    linarith only [mul_le_mul_of_nonneg_right hcost hL.le]
namespace Slack
variable {L W ρ σ ξ c : ℝ} {u : ℕ} (H : Slack L W ρ σ ξ c u)
include H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Wlarge : 1000 ≤ W := H.large.trans H.logW
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Wpos : 0 < W := by linarith [H.Wlarge]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small : 8192*W ≤ L := by
  linarith [H.σcost, mul_le_mul_of_nonneg_right H.σbound H.Lpos.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem u_le : (u:ℝ) ≤ W := by
  linarith [H.split, mul_nonneg (Nat.cast_nonneg u) (abs_nonneg (log ρ))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem five : 5 ≤ exp W := by linarith [H.Wlarge, Real.add_one_le_exp W]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two : 2 ≤ exp W := by linarith [H.five]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binary : (2:ℝ)^u ≤ exp W := by
  refine (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1] :
    (2:ℝ) ≤ exp 1) u).trans ?_
  rw [← exp_nat_mul, mul_one, exp_le_exp]
  exact H.u_le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass (hρ : 0 < ρ) : exp (-W) ≤ ρ ^ u := by
  nth_rw 1 [← exp_log hρ]
  rw [← exp_nat_mul, exp_le_exp]
  linarith [H.split, mul_le_mul_of_nonneg_left (neg_le_abs (log ρ)) (Nat.cast_nonneg u),
    Nat.cast_nonneg (α := ℝ) u]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gamma : exp (-W) ≤ (log L)^4/L := by
  have h : (1 : ℝ) ≤ (log L)^4 := one_le_pow₀ (by linarith [H.large])
  rw [exp_neg, inv_eq_one_div]
  exact (one_div_le_one_div_of_le H.Lpos ((exp_log H.Lpos).symm.le.trans
    (exp_le_exp.mpr H.logW))).trans (div_le_div_of_nonneg_right h H.Lpos.le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem density :
    exp (1 / ((log L)^4/L)) * (2 * (2:ℝ)^u) ≤ exp ((c+2)*L/(log L)^4) := by
  have hcost : 2 * (2:ℝ)^u ≤ exp 1 * exp (u:ℝ) := by
    have h : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    exact mul_le_mul h (by
      simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) h u)
      (by positivity) (exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hcost (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp, one_div, inv_div]
  rw [add_mul, add_div, mul_div_assoc 2]
  linarith only [H.raw, H.count]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem edits :
    100 * (((u:ℝ) + 1) * exp (-((log L)^1100)/2)) ≤ exp (-((log L)^1099)) := by
  have hL : 200 ≤ L := by linarith [H.Wlarge, H.small]
  have hpow : log L ≤ (log L)^1099 := le_self_pow₀ (by linarith [H.large]) (by decide)
  have hfac : 100 * ((u:ℝ)+1) ≤ exp (log L + log L) := by
    rw [exp_add, exp_log H.Lpos]
    linarith [H.u_le, H.small, mul_le_mul_of_nonneg_right hL H.Lpos.le]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hfac (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, show (log L)^1100 = (log L)^1099 * log L from pow_succ _ _]
  have hp : 0 ≤ (log L)^1099 := by linarith [H.large]
  linarith only [hpow, hp, mul_le_mul_of_nonneg_left H.large hp]
end Slack
end
end Bounty.Regular82.Trace
end SourcePrepScaleBase
section SourcePrepScale
namespace Bounty.Regular82.Trace
open Real Filter
noncomputable section
namespace Slack
variable {L W ρ σ ξ c : ℝ} {u : ℕ} (H : Slack L W ρ σ ξ c u)
include H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem room {n w : ℕ} (hn : 0 < (n:ℝ)) (hL : L = log n) (hρ : 0 < ρ)
    (hw : (n:ℝ)^(1-σ/1024) ≤ 2 * w) :
    Room n u w ρ σ (exp (-ξ*L/2)) (exp (-ξ*L/4)) := by
  rw [rpow_def_of_pos hn, ← hL] at hw
  have hsize : (n:ℝ)^(1-σ) ≤ ρ ^ u * w := by
    rw [rpow_def_of_pos hn, ← hL]
    calc
      _ ≤ exp (-W) * (exp (L * (1-σ/1024)) / 2) := by
        rw [← mul_div_assoc, le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
        refine (mul_le_mul_of_nonneg_left H.two (exp_pos _).le).trans ?_
        rw [← exp_add, ← exp_add, exp_le_exp]
        linarith [H.σcost, H.Wpos]
      _ ≤ _ := mul_le_mul (H.mass hρ) ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
        (by rw [mul_comm (w:ℝ)]; exact hw)) (by positivity) (by positivity)
  have hused : 4*((u:ℝ) + 2 ^ u * (n:ℝ)^(1/8:ℝ)) ≤ (n:ℝ)^(1-σ) := by
    rw [rpow_def_of_pos hn, rpow_def_of_pos hn, ← hL]
    have hcount : (u:ℝ) ≤ exp (W + L * (1/8)) := by
      apply H.u_le.trans
      linarith [Real.add_one_le_exp (W + L * (1/8)), H.Lpos]
    have htr : (2:ℝ)^u * exp (L * (1/8)) ≤ exp (W + L * (1/8)) := by
      rw [exp_add]
      exact mul_le_mul_of_nonneg_right H.binary (exp_pos _).le
    calc
      _ ≤ 8 * exp (W + L * (1/8)) := by linarith only [hcount, htr]
      _ ≤ exp W * exp (W + L * (1/8)) := mul_le_mul_of_nonneg_right
        (by linarith [H.Wlarge, Real.add_one_le_exp W]) (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_add, exp_le_exp]
        linarith [H.small, H.Lpos, mul_le_mul_of_nonneg_right H.σbound H.Lpos.le]
  have hop : 4 * ((2:ℝ)^u * (5 * ((exp (-ξ*L/2) / exp (-ξ*L/4))^2 * w))) ≤
      ρ^u * w := by
    rw [← exp_sub, ← mul_assoc 5, ← mul_assoc ((2:ℝ)^u), ← mul_assoc 4]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg w)
    refine le_trans ?_ (H.mass hρ)
    have h4 : (4:ℝ) ≤ exp W := by linarith [H.five]
    refine (mul_le_mul h4 (mul_le_mul H.binary
      (mul_le_mul_of_nonneg_right H.five (sq_nonneg _)) (by positivity) (exp_pos _).le)
      (by positivity) (exp_pos _).le).trans ?_
    rw [sq, ← exp_add, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
    linarith [H.ξcost, H.Wpos]
  exact ⟨hsize, by linarith only [hsize, hused, hop, rpow_pos_of_pos hn (1-σ)]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem price : cost u ≤ exp (2*W) := by
  rw [cost, two_mul W, exp_add]
  exact mul_le_mul H.two H.binary (by positivity) (exp_pos _).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem atom : (2:ℝ)^u * exp (-ξ*L/4) ≤ exp (-8*W) := by
  refine (mul_le_mul_of_nonneg_right H.binary (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith [H.ξcost, H.Wpos]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tuning {n : ℕ} (hn : 0 < (n:ℝ)) (hL : L = log n)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    TuningB n u ρ σ ((n:ℝ)^(1-σ/1024)) ((log L)^4/L)
      (exp (min (ξ/4) (σ/2048) * L)) (exp (-ξ*L/2)) (exp (-((log L)^1100)/2))
      (exp (-ξ*L/4)) ((n:ℝ)^(1-σ/64)) (exp ((c+2)*L/(log L)^4))
      (exp (-ξ*L/4)) (exp (-ξ*L/8)) (exp (-((log L)^1099))) := by
  have hcost : 0 ≤ cost u := by unfold cost; positivity
  refine ⟨hρ.le, hρ', exp_pos _, fun _ hw => H.room hn hL hρ hw, ?_, ?_, ?_, ?_,
    H.density, ?_, ?_, H.edits⟩
  · refine H.atom.trans ?_
    rw [neg_mul, exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (H.two.trans (exp_le_exp.mpr (by linarith [H.Wpos])))
  · refine (mul_le_mul H.atom H.price hcost (exp_pos _).le).trans (le_trans ?_ H.gamma)
    rw [← exp_add, exp_le_exp]
    linarith [H.Wpos]
  · refine (mul_le_mul (pow_le_pow_left₀ (by positivity) H.atom 2)
      (pow_le_pow_left₀ hcost H.price 3) (by positivity) (by positivity)).trans (le_trans ?_ H.gamma)
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp]
    push_cast
    linarith [H.Wpos]
  · rw [rpow_def_of_pos hn, rpow_def_of_pos hn, ← hL]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left H.price (exp_pos _).le) (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right (min_le_right (ξ/4) (σ/2048)) H.Lpos.le,
      H.σcost, H.Wpos]
  · refine (mul_le_mul_of_nonneg_left H.price (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith [H.ξcost, H.Wpos]
  · have h4 : (4:ℝ) ≤ exp W := by linarith [H.five]
    refine (mul_le_mul h4 (mul_le_mul_of_nonneg_right H.binary (exp_pos _).le)
      (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith [H.ξcost, H.Wpos]
end Slack
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tuningB {ρ σ ξ c : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hσ : 0 < σ)
    (hσ' : σ ≤ 1/4) (hξ : 0 < ξ) (_hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, (u:ℝ) ≤ c * log n / (log (log n))^4 →
      let L := log (n:ℝ)
      TuningB n u ρ σ ((n:ℝ)^(1-σ/1024)) ((log L)^4/L)
        (exp (min (ξ/4) (σ/2048) * L)) (exp (-ξ*L/2)) (exp (-((log L)^1100)/2))
        (exp (-ξ*L/4)) ((n:ℝ)^(1-σ/64)) (exp ((c+2)*L/(log L)^4))
        (exp (-ξ*L/4)) (exp (-ξ*L/8)) (exp (-((log L)^1099))) := by
  have ht : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    ht.eventually (eventually_slack (ρ := ρ) (c := c) hσ hξ hσ')] with n hn h
  intro u hu
  exact (h u hu).tuning (by exact_mod_cast hn) rfl hρ hρ'
end
end Bounty.Regular82.Trace
end SourcePrepScale
section SourcePoolFamily
namespace Bounty.Regular82.Pool
open Real Function
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S T S' T' R : Set V}
  {A : V → V → ZMod 2} {K H : V → V → ℝ} {ε δ η r : ℝ}
variable {m : ℕ} {s t a b : ℝ} {P P' : Set V → Set V → Prop}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Family.empty (R : Set V) (s : ℝ) (P : Set V → Set V → Prop) : Family R 0 s P := by
  refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩
  exact fun {i} => Fin.elim0 i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Family.single (R : Set V) (P : Set V → Set V → Prop) :
    Family R 1 R.ncard P := by
  refine ⟨fun _ => R, fun _ => Set.Subset.refl _, fun _ => le_rfl, ?_, ?_⟩
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  · intro i j hij
    exact (lt_irrefl i (Subsingleton.elim j i ▸ hij)).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Family.mono (h : Family R m s P) (hst : t ≤ s)
    (hP : ∀ X ⊆ R, ∀ Y ⊆ R, Disjoint X Y → s ≤ (X.ncard : ℝ) → s ≤ (Y.ncard : ℝ) →
      P X Y → P' X Y) : Family R m t P' := by
  obtain ⟨Q,hQ,hs,hd,hp⟩ := h
  exact ⟨Q,hQ,fun i => hst.trans (hs i),hd,fun i j hij =>
    hP _ (hQ i) _ (hQ j) (hd hij.ne) (hs i) (hs j) (hp i j hij)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Family.cons (hS : S ⊆ R) (hs : s ≤ (S.ncard : ℝ))
    (Q : Fin m → Set V) (hQ : ∀ i, Q i ⊆ R) (hsQ : ∀ i, s ≤ ((Q i).ncard : ℝ))
    (hd : Pairwise (Disjoint on Q)) (hp : ∀ i j, i < j → P (Q i) (Q j))
    (hD : ∀ i, Disjoint S (Q i)) (hP : ∀ i, P S (Q i)) : Family R (m+1) s P := by
  let Q' : Fin (m+1) → Set V := Fin.cons S Q
  have hz : Q' 0 = S := by simp [Q']
  have hu : ∀ i : Fin m, Q' i.succ = Q i := by simp [Q']
  refine ⟨Q',?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => rwa [hz]
    | succ i => rw [hu]; exact hQ i
  · intro i
    cases i using Fin.cases with
    | zero => rwa [hz]
    | succ i => rw [hu]; exact hsQ i
  · intro i j hij
    change Disjoint (Q' i) (Q' j)
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · rw [hz,hu]; apply hD
    · rw [hu,hz]; exact (hD _).symm
    · rw [hu,hu]; exact hd (fun e => hij (congrArg Fin.succ e))
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (lt_irrefl _ hij).elim
    · rw [hz,hu]; apply hP
    · exact (not_lt.mpr (Fin.zero_le _) hij).elim
    · rw [hu,hu]; exact hp _ _ (Fin.succ_lt_succ_iff.mp hij)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def HasSplit (G : SimpleGraph V) (W : Set V) (a r δ : ℝ) : Prop :=
  ∃ s t : ℝ, 2 ≤ s ∧ 2 ≤ t ∧ 6 * (a * W.ncard) ≤ s ∧ 6 * (a * W.ncard) ≤ t ∧
    RefSplit G W s t r δ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem HasSplit.prepare (h : HasSplit G R a r δ) (hδ : 0 < δ) :
    ∃ S T : Set V, S ⊆ R ∧ T ⊆ R ∧ Disjoint S T ∧
      a * R.ncard ≤ S.ncard ∧ a * R.ncard ≤ T.ncard ∧
      ∃ A : V → V → ZMod 2, RankLE S T A r ∧ ColLE G S T A (18 * δ) := by
  obtain ⟨_,_,hs,ht,hs',ht',h⟩ := h
  obtain ⟨S,T,hS,hT,hd,h₁,h₂,A,hr,he⟩ := h.disjoint hs ht hδ.le
  obtain ⟨U,hU,h₃,hc⟩ := he.trim (by linarith) (show 0 < 18 * δ by positivity) (by linarith)
  exact ⟨S,U,hS,hU.trans hT,hd.mono_right hU,by linarith,by linarith,A,
    hr.restrict (Set.Subset.refl _) hU,hc⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem iter_classes (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ)
    (split : ∀ W ⊆ R, s ≤ (W.ncard : ℝ) → HasSplit G W a r δ)
    {U : Set V} (hU : U ⊆ R) (hsize : s ≤ a^m * U.ncard) :
    Family U m (a^m * U.ncard) (fun X Y =>
      ∃ A : V → V → ZMod 2, RankLE X Y A r ∧ MeanLE G X Y A (18 * δ)) := by
  induction m generalizing U with
  | zero => apply Family.empty
  | succ m ih =>
    have hp : a^(m+1) * U.ncard ≤ (U.ncard : ℝ) :=
      mul_le_of_le_one_left (by positivity) (pow_le_one₀ ha.le ha')
    obtain ⟨S,T,hS,hT,hd,hs,ht,A,hr,hc⟩ := (split U hU (hsize.trans hp)).prepare hδ
    have ht' : a^(m+1) * U.ncard ≤ a^m * T.ncard := by
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    obtain ⟨Q,hQ,hsQ,hdQ,hpQ⟩ := ih (hT.trans hU) (hsize.trans ht')
    refine Family.cons hS ?_ Q (fun i => (hQ i).trans hT)
      (fun i => ht'.trans (hsQ i)) hdQ hpQ (fun i => hd.mono_right (hQ i)) ?_
    · rw [pow_succ, mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ha.le ha')).trans hs
    · intro i
      exact ⟨A,hr.restrict (Set.Subset.refl _) (hQ i),hc.mean (hQ i)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Block (G : SimpleGraph V) (R : Set V) (a r ε δ : ℝ) : Prop :=
  ∃ S T : Set V, S ⊆ R ∧ T ⊆ R ∧ Disjoint S T ∧
    2 * (a * R.ncard) ≤ S.ncard ∧ 2 * (a * R.ncard) ≤ T.ncard ∧
    ∃ A : V → V → ZMod 2, RankLE S T A r ∧ NormLE S T (sign A) ε ∧ MeanLE G S T A (δ/16)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Small (G : SimpleGraph V) (R : Set V) (m : ℕ) (a r ε δ : ℝ) : Prop :=
  Family R m (a * R.ncard) (fun X Y => Crossing G X Y r ε δ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_cost {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 < b) (hb' : b ≤ 1)
    (h₁ : x ≤ 2 * u) (h₂ : b * y ≤ 2 * v)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (he : 2 * ε ≤ η * b) :
    ε * √(x * y) ≤ η * √(u * v) := by
  have h₃ : b * x ≤ 2 * u := (mul_le_of_le_one_left hx hb').trans h₁
  have h₄ : b * √(x * y) ≤ 2 * √(u * v) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    calc
      _ = (b * x) * (b * y) := by ring
      _ ≤ (2 * u) * (2 * v) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ (η * b / 2) * √(x * y) := by gcongr; linarith
    _ = (η / 2) * (b * √(x * y)) := by ring
    _ ≤ (η / 2) * (2 * √(u * v)) := by gcongr
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Block.extend (h : Block G R a r ε δ) (hm : m ≤ 3)
    (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 1) (hR : 0 < (R.ncard : ℝ))
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hη : 0 ≤ η) (he : 2 * ε ≤ η * b)
    (tail : ∀ W ⊆ R, a * R.ncard ≤ W.ncard → Small G W m b r η δ) :
    Small G R (m+1) (b * a) r η δ := by
  obtain ⟨S,T,hS,hT,hd,hs,ht,A,hr,hn,he'⟩ := h
  obtain ⟨U,hU,hu,hc⟩ := he'.trim (by linarith [mul_pos ha hR])
    (show 0 < δ/8 by positivity) (by linarith)
  have hu' : a * R.ncard ≤ U.ncard := by linarith
  obtain ⟨Q,hQ,hsQ,hdQ,hpQ⟩ := tail U (hU.trans hT) hu'
  have hQ' : ∀ i, 0 < ((Q i).ncard : ℝ) := fun i =>
    lt_of_lt_of_le (mul_pos hb ((mul_pos ha hR).trans_le hu')) (hsQ i)
  obtain ⟨X,hX,hx,hcross⟩ := hc.trim hδ hm Q hQ hQ'
  have hsub : ∀ i, Q i ⊆ T := fun i => (hQ i).trans hU
  refine Family.cons (hX.trans hS) ?_ Q (fun i => (hsub i).trans hT) ?_ hdQ hpQ
    (fun i => hd.mono hX (hsub i)) ?_
  · rw [mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) hb').trans (by linarith)
  · intro i
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hu' hb.le).trans (hsQ i)
  · intro i
    refine ⟨A,hr.restrict hX (hsub i),hn.restrict hX (hsub i) ?_,hcross i⟩
    apply norm_cost (by positivity) (by positivity) (by positivity) (by positivity)
      hb hb' hx _ hε hη he
    calc
      _ ≤ b * (2 * U.ncard) := by gcongr
      _ = 2 * (b * U.ncard) := by ring
      _ ≤ 2 * ((Q i).ncard : ℝ) := by gcongr; exact hsQ i
end
end Bounty.Regular82.Pool
end SourcePoolFamily
section SourcePoolLocal
namespace Bounty.Regular82.Pool
open Real Filter
open scoped Classical
noncomputable section
variable {ρ σ C M : ℝ} {τ : ℕ → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich_restrict {V : Type*} [Fintype V] {G : SimpleGraph V} {R W : Set V}
    (hσ : 0 < σ) (hσ' : σ < 1/4) (hR : 1 ≤ (R.ncard : ℝ))
    (hr : Rich.IsRich G R ρ σ) (hw : W ⊆ R)
    (hs : (R.ncard : ℝ) ^ (1 - σ/16) ≤ W.ncard) :
    Rich5 G W ρ (σ/4) := by
  intro S hS hsize
  have h₁ : (R.ncard : ℝ) ^ (1 - σ) ≤ (W.ncard : ℝ) ^ (1 - σ/4) := by
    calc
      _ ≤ (R.ncard : ℝ) ^ ((1 - σ/16) * (1 - σ/4)) :=
        Real.rpow_le_rpow_of_exponent_le hR (by nlinarith [sq_nonneg σ])
      _ = _ := Real.rpow_mul (by positivity) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hs (by linarith)
  have h₂ : (R.ncard : ℝ) ^ (1/8 : ℝ) ≤ (W.ncard : ℝ) ^ (1/5 : ℝ) := by
    calc
      _ ≤ (R.ncard : ℝ) ^ ((1 - σ/16) * (1/5)) :=
        Real.rpow_le_rpow_of_exponent_le hR (by linarith)
      _ = _ := Real.rpow_mul (by positivity) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hs (by norm_num)
  refine le_trans ?_ ((hr S (hS.trans hw) (h₁.trans hsize)).trans h₂)
  apply Nat.cast_le.mpr
  exact Set.ncard_le_ncard (fun x hx => ⟨hw hx.1,hx.2⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_window {n w : ℝ} (hσ : σ < 1/4) (hn : 1 < n)
    (hw : n ^ (1 - σ/16) ≤ w) : log n / 2 ≤ log w := by
  have hn' := Real.log_pos hn
  have hh := Real.log_le_log (by positivity) hw
  rw [Real.log_rpow (by positivity)] at hh
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def LocalSplits (C ρ σ M D : ℝ) (τ : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (R : Set V), R.ncard = n →
    Rich.IsRich G R ρ σ →
    (∀ S ⊆ R, Regular G S → (S.ncard : ℝ) ≤ C * log R.ncard) →
    ∀ W ⊆ R, (R.ncard : ℝ) ^ (1 - σ/16) ≤ (W.ncard : ℝ) →
    RefSplit G W ((W.ncard : ℝ) ^ (1 - τ W.ncard / 64))
      ((W.ncard : ℝ) ^ (1 - τ W.ncard / 16))
      (D * (1 + log (1 / τ W.ncard)) * log W.ncard)
      (exp (-((log (log W.ncard)) ^ M)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_splits (split : SplitLemma) (hC : 0 < C)
    (hρ : 0 < ρ) (hρ' : ρ < 1/4) (hσ : 0 < σ) (hσ' : σ < 1/4) (hM : 0 < M)
    (hτ : ((∃ t : ℝ, 0 < t ∧ t ≤ σ/4 ∧ ∀ n, τ n = t) ∨
      (∃ b : ℝ, 0 < b ∧ ∀ n, τ n = (log (log n)) ^ (-b)))) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, LocalSplits C ρ σ M D τ n := by
  obtain ⟨D,hD,h⟩ := split ρ (σ/4) (4 * (C+1)) M hρ hρ' (by positivity)
    (by linarith) (by positivity) hM τ hτ
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - σ/16)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - σ/16)).comp tendsto_natCast_atTop_atTop
  refine ⟨D,hD,?_⟩
  filter_upwards [hlim.eventually (eventually_ge_atTop (N : ℝ)),eventually_gt_atTop (1:ℕ)]
    with n hn hn'
  intro V _ G R hR hr hbad W hw hs
  have hr' : 1 < (R.ncard : ℝ) := by rw [hR]; exact_mod_cast hn'
  have hW : N ≤ W.ncard := by
    have hn'' : (N : ℝ) ≤ (R.ncard : ℝ) ^ (1 - σ/16) := by rw [hR]; exact hn
    exact_mod_cast hn''.trans hs
  rcases hN W.ncard hW G W rfl (rich_restrict hσ hσ' hr'.le hr hw hs) with hreg|hsp
  · obtain ⟨S,hS,hsreg,hlarge⟩ := hreg
    have hlarge' := (Nat.le_ceil (4 * (C + 1) * log W.ncard)).trans
      (Nat.cast_le.mpr hlarge)
    have hw' := log_window hσ' hr' hs
    have hpos := Real.log_pos hr'
    exfalso
    nlinarith [hbad S (hS.trans hw) hsreg,mul_pos hC hpos,
      mul_le_mul_of_nonneg_left hw' hC.le]
  · exact hsp
end
end Bounty.Regular82.Pool
end SourcePoolLocal
section SourcePoolScale
namespace Bounty.Regular82.Pool
open Real Filter
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def power (n : ℕ) (α : ℝ) := exp (-α * log n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def err (n : ℕ) (M : ℝ) := exp (-((log (log n)) ^ M))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def wide (n : ℕ) (σ : ℝ) := (n : ℝ) ^ (1 - σ/16)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Context {V : Type} [Fintype V] (G : SimpleGraph V) (R : Set V)
    (n : ℕ) (C ρ σ : ℝ) : Prop where
  size : R.ncard = n
  rich : Rich.IsRich G R ρ σ
  bound : ∀ S ⊆ R, Regular G S → (S.ncard : ℝ) ≤ C * log R.ncard
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Extraction : Prop :=
  ∀ ρ σ M α D : ℝ, 0 < ρ → ρ < 1/4 → 0 < σ → σ < 1/4 →
    0 < M → 0 < α → α < σ/8 → 0 < D →
  ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ n : ℕ in atTop,
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (R W S T : Set V) (A : V → V → ZMod 2),
    R.ncard = n → Rich.IsRich G R ρ σ → W ⊆ R → wide n σ ≤ W.ncard →
    S ⊆ W → T ⊆ W → Disjoint S T →
    power n (α/2) * W.ncard ≤ S.ncard → power n (α/2) * W.ncard ≤ T.ncard →
    RankLE S T A (D * log n) → MeanLE G S T A (err n M / 64) →
    ∃ X Y : Set V, X ⊆ S ∧ Y ⊆ T ∧
      2 * (power n α * W.ncard) ≤ X.ncard ∧ 2 * (power n α * W.ncard) ≤ Y.ncard ∧
      NormLE X Y (sign A) (power n ξ) ∧ MeanLE G X Y A (err n M / 16)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Reassembly : Prop :=
  ∀ ρ σ M D : ℝ, 0 < ρ → ρ < 1/4 → 0 < σ → σ < 1/4 →
    0 < M → 0 < D → ∀ᶠ n : ℕ in atTop,
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (R S T : Set V) (A : V → V → ZMod 2),
    R.ncard = n → Rich.IsRich G R ρ σ → S ⊆ R → T ⊆ R → Disjoint S T →
    wide n σ ≤ S.ncard → wide n σ ≤ T.ncard →
    RankLE S T A (D * (1 + log (log (log n))) * log n) →
    MeanLE G S T A (err n M ^ 3 / 64) → NormLE S T (sign A) (err n M / 2)
variable {n : ℕ} {α β : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem power_pos (n : ℕ) (α : ℝ) : 0 < power n α := exp_pos _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem err_pos (n : ℕ) (M : ℝ) : 0 < err n M := exp_pos _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem power_anti (hn : 1 < n) (h : α ≤ β) : power n β ≤ power n α := by
  have hh : 0 ≤ log n := log_nonneg (by exact_mod_cast hn.le)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) hh)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem power_le_one (hn : 1 < n) (h : 0 ≤ α) : power n α ≤ 1 :=
  (power_anti hn h).trans_eq (by simp [power])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem power_add (n : ℕ) (α β : ℝ) : power n (α+β) = power n α * power n β := by
  unfold power
  rw [← exp_add]
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem power_mul (hn : 1 < n) (α β : ℝ) :
    power n α * (n : ℝ) ^ (1 - β) = (n : ℝ) ^ (1 - (α+β)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [power, Real.rpow_def_of_pos hn', Real.rpow_def_of_pos hn', ← exp_add]
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem power_mul_card (hn : 1 < n) (α : ℝ) :
    power n α * n = (n : ℝ) ^ (1 - α) := by
  simpa using power_mul hn α 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem loglog_lim : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_lim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem power_cost (hα : 0 < α) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, K * power n α ≤ power n (α/2) := by
  filter_upwards [log_lim.eventually (eventually_ge_atTop (2 * log K / α))] with n hn
  have h := (div_le_iff₀ hα).mp hn
  unfold power
  nth_rw 1 [← Real.exp_log hK]
  rw [← exp_add, Real.exp_le_exp]
  linarith
end
end Bounty.Regular82.Pool
end SourcePoolScale
section SourceAffineTuning
namespace Bounty.Regular82.Trace
open Real Filter
open scoped Classical
noncomputable section
variable {σ D ξ c L x : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tuning_cap (hσ : 0 < σ) (hσ' : σ < 1/4) (hD : 0 < D) (hξ : 0 < ξ) :
    0 < min (ξ/8) (σ/4096)/(2*(D+1)*log 2) ∧
    min (ξ/8) (σ/4096)/(2*(D+1)*log 2) ≤ 1 := by
  have h : (1:ℝ)/2 ≤ log 2 := by
    have hh := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at hh
    linarith
  have h₂ : 0 < log 2 := by linarith
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith [min_le_right (ξ/8) (σ/4096), mul_pos hD h₂]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tuning_fraction (hD : 0 < D) (hc : 0 < c)
    (hL : 0 < L) (hx : 1 ≤ x) (hxc : 1 / c ≤ x) :
    1 / (x^4 / L) ≤ c * L ∧
    exp (c/(2*(D+1)*log 2) * (2 * (D * L) * log 2)) * exp (1 / (x^4/L)) ≤
      exp (2*c*L) := by
  have hx' : 0 < x := by linarith
  have h₂ := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have h₁ : 1 / (x^4 / L) ≤ c * L := by
    have hb : 1 / c ≤ x^4 := hxc.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hx (by decide : (1:ℕ) ≤ 4))
    rw [div_div_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hb) hL.le]
  refine ⟨h₁, ?_⟩
  have he : c/(2*(D+1)*log 2) * (2 * (D * L) * log 2) ≤ c*L := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [mul_pos (mul_pos hc hL) h₂]
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tuning_reference (hc : 2*c ≤ ξ/4) (hL : 0 < L)
    (hl : 2*log 2 ≤ ξ*L) :
    exp (-ξ*L) * √(2 * exp (2*c*L)) ≤ exp (-ξ*L/2) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [mul_pow, Real.sq_sqrt (by positivity), sq, sq, ← Real.exp_add, ← Real.exp_add]
  have he : (2:ℝ) * exp (2*c*L) = exp (log 2 + 2*c*L) := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]
  rw [he, ← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hc hL.le,
    Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tuning_trim (hx : 1 ≤ x) (h : 2*log 2 ≤ x) :
    2 * exp (-(x^1100)) ≤ exp (-(x^1100)/2) := by
  have he : x ≤ x^1100 := by
    simpa only [pow_one] using pow_le_pow_right₀ hx (by decide : (1:ℕ) ≤ 1100)
  nth_rw 1 [← Real.exp_log (show (0:ℝ) < 2 by norm_num)]
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [he,h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tuningA (hσ : 0 < σ) (hσ' : σ < 1/4) (hD : 0 < D) (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, TuningA ((n:ℝ)^(1-σ/1024)) (D * log n)
      (exp (-ξ * log n)) (exp (-(log (log n)^1100)))
      (min (ξ/8) (σ/4096)/(2*(D+1)*log 2)) (log (log n)^4/log n)
      (exp (min (ξ/4) (σ/2048) * log n)) (exp (-ξ * log n / 2))
      (exp (-(log (log n)^1100) / 2)) := by
  let c := min (ξ/8) (σ/4096)
  have hc : 0 < c := by unfold c; positivity
  have he : min (ξ/4) (σ/2048) = 2*c := by
    unfold c
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    congr 1 <;> ring
  have hc' : 2*c ≤ ξ/4 := by rw [← he]; exact min_le_left _ _
  have hs : 3*c ≤ 1-σ/1024 := by
    have : c ≤ σ/4096 := min_le_right _ _
    linarith
  filter_upwards [eventually_gt_atTop (1:ℕ),
    Pool.loglog_lim.eventually (eventually_ge_atTop 1),
    Pool.loglog_lim.eventually (eventually_ge_atTop (1/c)),
    Pool.loglog_lim.eventually (eventually_ge_atTop (2*log 2)),
    Pool.log_lim.eventually (eventually_ge_atTop (2*log 2/ξ))]
    with n hn hx hx' hx'' hl
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hn'' := zero_lt_one.trans hn'
  have hL := Real.log_pos hn'
  have hx₀ : 0 < log (log n) := by linarith
  have hγ : 0 < log (log n)^4/log n := by positivity
  have hf := tuning_fraction hD hc hL hx hx'
  rw [he]
  refine ⟨by positivity, (exp_pos _).le, (exp_pos _).le, (tuning_cap hσ hσ' hD hξ).1.le,
    hγ, Real.one_le_exp_iff.mpr (by positivity), (exp_pos _).le, exp_pos _,
    tuning_trim hx hx'', hf.2, ?_, tuning_reference hc' hL ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < 1 / (log (log n)^4/log n) by positivity)
    rw [← mul_assoc _ (log (log n)^4/log n), div_mul_cancel₀ _ hγ.ne', one_mul,
      Real.rpow_def_of_pos hn'']
    calc
      _ ≤ exp (c*log n) * exp (2*c*log n) := mul_le_mul_of_nonneg_right
        (hf.1.trans (by linarith [Real.add_one_le_exp (c * log n)])) (exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_right hs hL.le]
  · rw [mul_comm ξ]
    exact (div_le_iff₀ hξ).mp hl
  rw [Real.exp_le_exp]
  linarith [mul_pos hξ hL]
end
end Bounty.Regular82.Trace
end SourceAffineTuning
section SourceBankStamp
namespace Bounty.Regular82.Bank
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def stampFintype : Fintype Trace.Stamp := by
  have hc : Fintype.card (State × Bool) = 216 := by
    rw [Fintype.card_prod, state_card, Fintype.card_bool]
  let e : Trace.Stamp ≃ (Fin 216 → Bool) :=
    Equiv.arrowCongr (Fintype.equivFinOfCardEq hc) (Equiv.refl Bool)
  exact Fintype.ofEquiv _ e.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem AtScale.halfReceipts [Fintype Trace.Stamp] {C L : ℝ} {S : Type}
    [Fintype S] [DecidableEq S] {D : Design (Scale.width L) S} (h : AtScale C L S D) :
    (Fintype.card (Trace.Receipt S (Fin (trials L)) × Trace.Receipt S (Fin (trials L)) ×
      Trace.Receipt S (Fin (trials L))) : ℝ) / 2 ≤
      ((univ.filter (Trace.Hits (I:=S) (T:=Fin (trials L)) Trace.blank)).card : ℝ) := by
  have hh := h.success Trace.blank
  rw [one_div, inv_mul_eq_div] at hh
  exact hh
end
end Bounty.Regular82.Bank
end SourceBankStamp
section SourceTraceScale
namespace Bounty.Regular82.Trace
noncomputable section
open Real Filter
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prepare {ρ σ D ξ C : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hσ : 0 < σ) (hσ' : σ < 1/4) (hD : 0 < D) (hξ : 0 < ξ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ {V S : Type} [Fintype V] [Fintype S] (G : SimpleGraph V) (R : Set V),
      R.ncard = n → Rich.IsRich G R ρ σ →
      Pool.Four G R ((n:ℝ)^(1-σ/1024)) (D * log n)
        (exp (-ξ * log n)) (exp (-(log (log n)^1100))) →
      ∀ (bank : Bank.Design (Scale.width (log n)) S), Bank.AtScale C (log n) S bank →
      CanPrepare G R bank ((n:ℝ)^(1-σ/64)) (D * log n)
        (min (ξ/8) (σ/4096)/(2*(D+1)*log 2))
        (exp ((Bank.expandedBound C+2) * log n / (log (log n))^4))
        (exp (-ξ*log n/4)) (exp (-ξ*log n/8)) (exp (-((log (log n))^1099)))
        (8 * ((log (log n))^4 / log n)) := by
  have ht : Tendsto (fun n : ℕ => log (log (n:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [tuningA hσ hσ' hD hξ,
    tuningB hρ hρ' hσ hσ'.le hξ (Bank.expandedBound_pos hC),
    ht.eventually (eventually_gt_atTop (0:ℝ))] with n ha hb hl
  intro V S _ _ G R hR hr ho bank h
  let _ : Fintype Stamp := Bank.stampFintype
  let _ : DecidableEq S := Classical.typeDecidableEq _
  let T := Fin (Bank.trials (log n))
  have hu : (Fintype.card (Index (Scale.width (log n)) S T) : ℝ) ≤
      Bank.expandedBound C * log n / (log (log n))^4 :=
    (le_div_iff₀ (pow_pos hl 4)).mpr h.enlarged
  have hB := hb _ hu
  have hf : Frequent S T := h.halfReceipts
  have hB' : TuningB R.ncard (Fintype.card (Index (Scale.width (log n)) S T))
      ρ σ ((n:ℝ)^(1-σ/1024)) ((log (log n))^4/log n)
      (exp (min (ξ/4) (σ/2048) * log n)) (exp (-ξ*log n/2))
      (exp (-((log (log n))^1100)/2)) (exp (-ξ*log n/4)) ((n:ℝ)^(1-σ/64))
      (exp ((Bank.expandedBound C+2)*log n/(log (log n))^4)) (exp (-ξ*log n/4))
      (exp (-ξ*log n/8)) (exp (-((log (log n))^1099))) := by rw [hR]; exact hB
  exact prepare bank hr ho ha hB' hf
end
end Bounty.Regular82.Trace
end SourceTraceScale
section SourceTraceStage
namespace Bounty.Regular82.Trace
noncomputable section
open Real Filter
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bank_preparation {ρ σ D ξ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1/4)
    (hσ : 0 < σ) (hσ' : σ < 1/4) (hD : 0 < D) (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (R : Set V),
      R.ncard = n → Rich.IsRich G R ρ σ →
      ∀ {B density : ℝ}, Pool.Conclusion G R σ D ξ 1100 B density →
      ∃ (S : Type) (_ : Fintype S) (bank : Bank.Design (Scale.width (log n)) S),
        Bank.AtScale C (log n) S bank ∧
        CanPrepare G R bank ((n:ℝ)^(1-σ/64)) (D * log n)
          (min (ξ/8) (σ/4096)/(2*(D+1)*log 2))
          (exp ((Bank.expandedBound C+2) * log n / (log (log n))^4))
          (exp (-ξ*log n/4)) (exp (-ξ*log n/8)) (exp (-((log (log n))^1099)))
          (8 * ((log (log n))^4 / log n)) := by
  obtain ⟨C,hC,hc⟩ := Bank.scaled
  have ht : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually hc, eventually_prepare hρ (by linarith) hσ hσ' hD hξ hC]
    with n hb hp
  intro V _ G R hn hr B density hc
  obtain ⟨S,hs,bank,hbank⟩ := hb
  refine ⟨S,hs,bank,hbank,hp G R hn hr ?_ bank hbank⟩
  have hf := hc.four
  have hpow (x : ℝ) : x ^ (1100:ℝ) = x ^ (1100:ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast x 1100
  rw [hn,hpow] at hf
  exact hf
end
end Bounty.Regular82.Trace
end SourceTraceStage
section SourcePostParameters
namespace Bounty.Regular82.Post
open Real Filter Scale Bank Parity Selection
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def spaceRate (D : ℝ) := 2 * D * log 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def capRate (ξ σ D : ℝ) := min (ξ/8) (σ/4096) / (2*(D+1)*log 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Parameters (A ξ l D a L : ℝ) where
  m : ℕ
  g : ℕ
  u : ℕ
  N : ℕ
  δ : ℝ
  α : ℝ
  W : ℝ
  η : ℝ
  ρ : ℝ
  env : Envelope A L ξ ρ
  cut : 3 ≤ CBS.cutoff A L
  rows : Ent.RowBound l D (ξ/8) a L m
  spec : Ent.RowBound l D δ a L g
  prior : Ent.PriorBound l D δ a L
  ready : ScaleCB.Ready A δ α (spaceRate D) W η L g (u+1) 7
  budget : Support82.Budget A (ξ/8) δ L m u ⌊α * L⌋₊
  sample : Tilt.SamplingScale A (1/(2*A)) (ξ/8) η ρ (spaceRate D) L N
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem parameters {A ξ D σ H : ℝ} (hA : 1 ≤ A) (hξ : 0 < ξ) (hD : 0 < D)
    (hσ : 0 < σ) (hσ' : σ < 1/4) (hg : Ent.GGMT 2 H) (hH : 1 ≤ H) (a : ℝ) :
    ∀ᶠ L : ℝ in atTop, Nonempty (Parameters A ξ (capRate ξ σ D) D a L) := by
  have ha := zero_lt_one.trans_le hA
  have hξ' : 0 < ξ / 8 := by positivity
  have hB : 0 ≤ spaceRate D := by unfold spaceRate; positivity
  have hl : 0 < capRate ξ σ D := by unfold capRate; positivity
  have hl' : capRate ξ σ D ≤ 1 := by
    have h2 : (1:ℝ)/2 ≤ log 2 := by
      have he := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
      rw [log_inv] at he
      linarith
    unfold capRate
    rw [div_le_iff₀ (by positivity)]
    apply (min_le_right _ _).trans
    linarith [mul_nonneg hD.le (by positivity : (0:ℝ) ≤ log 2)]
  obtain ⟨m,_,_,hm⟩ := Ent.eventually_row_bound hg hH hl hl' hD hξ'
  obtain ⟨δ,α,u,hδ,_,hb,hr⟩ := ScaleCB.choose hA hξ' hB m 7
  obtain ⟨g,hg',_,hs⟩ := Ent.eventually_row_bound hg hH hl hl' hD hδ
  obtain ⟨W,η,hη,hw⟩ := hr g hg'
  obtain ⟨ρ,hρ,ht⟩ := Tilt.eventually_sampling hA
    (show 0 < 1/(2*A) by positivity) hξ' hη hB
  filter_upwards [envelope hA hρ ξ, CBS.cutoff_large hA 0 3, hm a, hs a,
    Ent.eventually_prior_bound hg hH hl hl' hD hδ a, hw, hb, ht] with L he hc hr₁ hr₂ hp hw' hb' ht'
  obtain ⟨N,hN⟩ := ht'
  have hc' : 3 ≤ CBS.cutoff A L := by
    rw [pow_zero, mul_one] at hc
    exact_mod_cast hc
  exact ⟨⟨m,g,u,N,δ,α,W,η,ρ,he,hc',hr₁.2,hr₂.2,hp,hw',hb',hN⟩⟩
end
end Bounty.Regular82.Post
end SourcePostParameters
section SourcePostFinite
namespace Bounty.Regular82.Post
open Real Scale Bank Parity Selection
open scoped Classical
noncomputable section
variable {V S I F : Type} [Fintype V] [Fintype S] [Fintype I] [Fintype F] [AddCommGroup F]
    {A ξ l D a L c : ℝ} {G : SimpleGraph V} {bank : Design (width L) S} {R : Set V}
    {Q : Bool → Finset V} {P W T : Finset V} {f : Vertex S → V} {word : V → Word (width L)}
    {ordEdit : Bool → V → Prop} {sendEdit : V → Prop}
    {B : Bool → V → V → ZMod 2} {Apm : V → V → ZMod 2}
    {p : V → F} {b : Bool → V → ℝ} {k : Bool → V → F → ℝ}
    {center size ε δ η γ : ℝ} {w : I → Word (width L)} {s : F} {μ : Law (I → V)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Parameters.realize (z : Parameters A ξ l D a L)
    (hscale : AtScale c L S bank) (hi : Fintype.card I = senders L)
    (hp : Trace.Prepared G R bank Q P W T B Apm f word ordEdit sendEdit p b k
      center size (D*L) l (exp (a*L/(log L)^4)) ε δ η γ)
    (hrep : ∀ u x, x ∈ Q u → ∀ y, Pool.sign (B u) x y = b u x * k u x (p y))
    (hw : wordOK L w)
    (hsel : Condition.Selected G Q P B sendEdit word p k w s μ center
      (Condition.prior L / Fintype.card F) (Condition.momentLimit L) (Condition.alpha L))
    {C : Bool × Fin z.N → Set V}
    (hord : Condition.OrdinaryData G Q P B ordEdit word k s μ C
      (Condition.classSize A L) (Condition.theta L) (Condition.qeBound A L)
      (Condition.wordCost ξ L)) : HasSample G (A / 2 * L) := by
  have hi' : 0 < Fintype.card I := hi.symm ▸ hscale.positive
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hi'
  obtain ⟨_,hν,hU,hop⟩ := Spectrum.graph_inputs hord hsel.pre
    (by unfold Condition.classSize; positivity) hp.disQ
  have hz := bounded_order hp.order
  have tr := Tilt.select_for_moments z.budget z.sample
    (Ent.rowMoment p (Spectrum.fiberWeights P word w)) Ent.χ p
    (Spectrum.fiberWeights P word w) (Spectrum.reference Q B) i₀ B sendEdit
    hi hz (z.rows hp w) (sq_nonneg _) z.env.norm (Ent.χ_abs hp.binary)
    hν hU hop hord.size_le hord.op
  refine finish_trial z.env.pos z.env.num hscale hi hp hsel hord hw le_rfl le_rfl le_rfl tr ?_
  intro n x hsize hx hgood hwin
  let o := Tilt.ordinarySide (n := n)
  have hm (j : Pos n) : x j ∈ Q (o j) := hord.sub j.1 (hx j)
  have hsign := z.prior hp hsel hi hm z.budget.cutoff z.cut hgood
  have hb : 0 ≤ 1 / L^7 := by have := z.env.pos; positivity
  refine from_tests (e := fun j => Spectrum.reference Q B (x j)) ?_ (fun j => (hwin j).2.1)
    hb le_rfl hb le_rfl hsign ?_
  · intro j v
    rw [Spectrum.reference_pos hord hp.disQ hx j v]
    exact Moment.reference_one B o x j v
  · obtain ⟨v,σ,he,hσ,hvs,_⟩ := Support82.ordinary_chars hp hrep hord x hx
    have hwnd (j : Pos n) :
        |(req G x (Fintype.card I) j : ℝ) - (senders L : ℝ)/2| ≤ 3 * tol A L := by
      have h := (hwin j).2.2.2
      rw [hi] at h ⊢
      exact h.trans z.env.width
    have hm' : μ.wt = Fourier.prior (Spectrum.joint (Spectrum.fiberWeights P word w))
        (Transform.total p) s := by
      obtain ⟨_,_,heq⟩ := Spectrum.fiber_prior hsel.pre
      rw [heq]
      rfl
    exact MarkedQC.suite_estimate z.ready z.budget (Spectrum.fiberWeights P word w) p Ent.χ
      (Spectrum.reference Q B) i₀ (Moment.query G B o sendEdit) x v σ
      (req G x (Fintype.card I)) s (Fintype.card (AddChar F ℂ)) (by positivity)
      (z.env.mass.trans (prior_scale hsel.pre)) (Ent.binaryOrthogonal hp.binary s)
      hν.nonneg hν.total (Ent.χ_abs hp.binary) chi_zero (Ent.χ_add_right hp.binary)
      zero_chi (Ent.χ_add_left hp.binary) (Ent.dual_binary hp.binary) he hσ hvs
      (z.spec hp w) (z.env.count _ hsize) hz hi (fun j => (hwin j).1) hwnd
      z.env.tilt hgood μ hm'
end
end Bounty.Regular82.Post
end SourcePostFinite
section SourceConditionMatrix
namespace Bounty.Regular82.Condition
open Finset Real Filter Selection Scale
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_matrix {A₀ σ ξ : ℝ} (hA : 1 ≤ A₀) (hs : 0 < σ)
    (hs' : σ < 1/4) (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, let L := log (n : ℝ);
      ∀ {V F S : Type} [Fintype V] [Fintype F] [AddCommGroup F]
        {G : SimpleGraph V} {R : Set V} {P W T : Finset V} {Q : Bool → Finset V} {N : ℕ}
        {A : Bool → V → V → ZMod 2} {Apm : V → V → ZMod 2}
        {ordEdit : Bool → V → Prop} {sendEdit : V → Prop}
        {p : V → F} {b : Bool → V → ℝ} {χ : Bool → V → F → ℝ}
        {d l K rank D : ℝ} {bank : Bank.Design (width L) S}
        {a : Bank.Vertex S → V} {word : V → Bank.Word (width L)},
        R.ncard = n →
        Pool.Conclusion G R σ D ξ 1100 83 (gpFraction L) →
        Trace.Prepared G R bank Q P W T A Apm a word ordEdit sendEdit p b χ
          d ((n:ℝ)^(1-σ/64)) rank l K (opCost ξ L) (wordCost ξ L) (prior L) (gamma L) →
        N ≤ ⌈(log L)^(83:ℝ)⌉₊ →
        ∃ w : Post.Words L, ∃ s μ, ∃ C : Bool × Fin N → Set V, Post.wordOK L w ∧
          Selected G Q P A sendEdit word p χ w s μ d
            (prior L / Fintype.card F) (momentLimit L) (alpha L) ∧
          OrdinaryData G Q P A ordEdit word χ s μ C
            (classSize A₀ L) (theta L) (qeBound A₀ L) (wordCost ξ L) := by
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_condition hA hs hs' hξ,
    hl.eventually (Matrix82.scaled_words (by norm_num : (0:ℝ) < 1/16))] with n hn hw
  intro L V F S _ _ _ G R P W T Q N A Apm ordEdit sendEdit p b χ d l K rank
    D bank a word hr pool prep hN
  exact hn (I := Post.Y L) hr pool prep hN (Fintype.card_fin _)
    (Post.wordOK L) (fair_event hw)
end
end Bounty.Regular82.Condition
end SourceConditionMatrix
section SourcePoolOrdCost
namespace Bounty.Regular82.Pool
open Real Filter
open scoped Classical
noncomputable section
variable {n w : ℕ} {σ ρ C M B D : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def step (B : ℝ) (n : ℕ) := ((log (log n)) ^ (B + 2))⁻¹
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tau (B : ℝ) (w : ℕ) := (log (log w)) ^ (-(B+4))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def allowance (D B : ℝ) (n : ℕ) :=
  (D * (1 + (B + 4))) * (1 + log (log (log n))) * log n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem step_cost (B : ℝ) : ∀ᶠ n : ℕ in atTop,
    6 * power n (step B n) ≤ power n (step B n / 2) := by
  have h := (tendsto_exp_div_rpow_atTop (B+2)).comp loglog_lim
  filter_upwards [h.eventually (eventually_ge_atTop (2 * log 6)),eventually_gt_atTop (1:ℕ)]
    with n hn hn'
  have hL := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn')
  change 2 * log 6 ≤ exp (log (log n)) / (log (log n)) ^ (B+2) at hn
  rw [exp_log hL,div_eq_mul_inv,mul_comm (log (n : ℝ))] at hn
  unfold power step
  nth_rw 1 [← Real.exp_log (show (0:ℝ) < 6 by norm_num)]
  rw [← exp_add,Real.exp_le_exp]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tau_le_step (hB : 0 < B) (hw : 1 ≤ log (log w))
    (hn : 1 ≤ log (log n)) (hwn : log (log n) ≤ 2 * log (log w))
    (hbig : (2:ℝ)^(B+4) ≤ log (log n)^2) :
    tau B w ≤ step B n := by
  have hw' : 0 < log (log w) := by linarith
  have hn' : 0 < log (log n) := by linarith
  unfold tau step
  rw [Real.rpow_neg hw'.le]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (show (0:ℝ) < 2 by norm_num) (B+4))
  calc
    _ ≤ log (log n)^2 * log (log n)^(B+2) := by gcongr
    _ = log (log n)^(B+4) := by
      rw [← Real.rpow_two, ← Real.rpow_add hn']
      congr 1
      ring
    _ ≤ (2 * log (log w))^(B+4) := Real.rpow_le_rpow hn'.le hwn (by positivity)
    _ = _ := Real.mul_rpow (by norm_num) hw'.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_cost (hn : 1 < n) (hB : 0 < B) (h : 2 ≤ log (log n)) :
    exp (-(log n / log (log n))) ≤ (power n (step B n))^⌈(log (log n))^B⌉₊ := by
  let x := log (log n)
  have hx : 0 < x := by unfold x; linarith
  have hx' : 1 ≤ x := by unfold x; linarith
  have hceil : (⌈x^B⌉₊ : ℝ) ≤ 2 * x^B := by
    linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hx.le B),Real.one_le_rpow hx' hB.le]
  have hm : (⌈x^B⌉₊ : ℝ) * (x^(B+2))⁻¹ ≤ x⁻¹ := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),Real.rpow_add hx,Real.rpow_two]
    refine hceil.trans ?_
    calc
      _ ≤ x * x^B := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by field_simp
  have hL := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  unfold power step
  rw [← Real.exp_nat_mul,Real.exp_le_exp,div_eq_mul_inv]
  change -(log n * x⁻¹) ≤ (⌈x^B⌉₊ : ℝ) * (-(x^(B+2))⁻¹ * log n)
  linarith [mul_le_mul_of_nonneg_left hm hL.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_cost (hB : 0 < B) (hD : 0 < D) (hw : 1 ≤ log (log w))
    (hw' : 4 ≤ (w : ℝ)) (hwn : w ≤ n) :
    D * (1 + log (1 / tau B w)) * log w ≤ allowance D B n := by
  have hL := Real.log_pos (show 1 < (w : ℝ) by linarith)
  have hLL : 0 < log (log w) := by linarith
  have h₁ := Real.log_le_log (show 0 < (w : ℝ) by linarith)
    (show (w : ℝ) ≤ n by exact_mod_cast hwn)
  have h₂ := Real.log_le_log hL h₁
  have h₃ := Real.log_le_log hLL h₂
  have h₄ := Real.log_nonneg hw
  unfold allowance tau
  rw [Real.rpow_neg hLL.le,one_div,inv_inv,Real.log_rpow hLL]
  apply mul_le_mul _ h₁ hL.le (by have : 0 ≤ log (log (log n)) := h₄.trans h₃; positivity)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD.le
  nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ B+4 by positivity)]
end
end Bounty.Regular82.Pool
end SourcePoolOrdCost
section SourcePoolFour
namespace Bounty.Regular82.Pool
open Real Filter
open scoped Classical
noncomputable section
variable {n w : ℕ} {σ M d κ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wide_lim (hσ : σ < 1/4) : Tendsto (fun n : ℕ => wide n σ) atTop atTop :=
  (tendsto_rpow_atTop (by linarith : 0 < 1 - σ/16)).comp tendsto_natCast_atTop_atTop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wide_pos (hn : 1 < n) (σ : ℝ) : 0 < wide n σ := by
  have hn' : 0 < n := by omega
  unfold wide
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem loglog_window (hσ : σ < 1/4) (hn : 1 < n) (hw : wide n σ ≤ w) :
    log (log n) - log 2 ≤ log (log w) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hl := log_window hσ hn' hw
  have hp := Real.log_pos hn'
  rw [← Real.log_div hp.ne' (by norm_num)]
  exact Real.log_le_log (by positivity) hl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_exponent {x y : ℝ} (hM : 0 < M) (hx : 1 ≤ x)
    (hy : 0 < y) (hw : x ≤ 2*y) (h : (2:ℝ)^M * (3 + log 2000) ≤ y^2) :
    3 * x^M + log 2000 ≤ y^(M+2) := by
  have h₁ : 1 ≤ x^M := Real.one_le_rpow hx hM.le
  have h₂ : x^M ≤ (2:ℝ)^M * y^M := by
    rw [← Real.mul_rpow (by norm_num) hy.le]
    exact Real.rpow_le_rpow (by linarith) hw hM.le
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ 2000 by norm_num)
  calc
    _ ≤ x^M * (3 + log 2000) := by nlinarith
    _ ≤ ((2:ℝ)^M * y^M) * (3 + log 2000) := by gcongr
    _ = y^M * ((2:ℝ)^M * (3 + log 2000)) := by ring
    _ ≤ y^M * y^2 := by gcongr
    _ = _ := by rw [Real.rpow_add hy, Real.rpow_two]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem error_window (hσ : σ < 1/4) (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, wide n σ ≤ w →
      2000 * err w (M+2) ≤ err n M ^ 3 ∧ err n M ≤ 1 ∧
      log (log n) ≤ 2 * log (log w) ∧ 1 ≤ log (log w) := by
  let c := (2:ℝ)^M * (3 + log 2000)
  filter_upwards [eventually_gt_atTop (1:ℕ),
    loglog_lim.eventually (eventually_ge_atTop (1 + 2 * log 2 + √c))] with n hn h
  intro w hw
  change 1 + 2 * log 2 + √c ≤ log (log n) at h
  have h₁ := loglog_window hσ hn hw
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have h₂ : 1 ≤ log (log n) := by linarith [Real.sqrt_nonneg c]
  have h₃ : 1 ≤ log (log w) := by linarith [Real.sqrt_nonneg c]
  have h₄ : log (log n) ≤ 2 * log (log w) := by linarith [Real.sqrt_nonneg c]
  have h₅ : c ≤ log (log w)^2 := (Real.sq_sqrt (show 0 ≤ c by
    unfold c
    have := Real.log_nonneg (show (1:ℝ) ≤ 2000 by norm_num)
    positivity)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2)
  refine ⟨?_,?_,h₄,h₃⟩
  · have h₆ := cost_exponent hM h₂ (by linarith) h₄ h₅
    unfold err
    nth_rw 1 [← Real.exp_log (show (0:ℝ) < 2000 by norm_num)]
    rw [← exp_add,← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    linarith
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (Real.rpow_nonneg (by linarith) M))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem side_compare (hw : 4 ≤ (w : ℝ)) (hwn : w ≤ n)
    (hd : 0 ≤ d) (hd' : d ≤ 1/2) (hκ : d ≤ κ) :
    2 ≤ (w : ℝ) ^ (1-d) ∧ power n κ * w ≤ (w : ℝ) ^ (1-d) := by
  have hw' : 1 ≤ (w : ℝ) := by linarith
  have hw'' : 0 < (w : ℝ) := by linarith
  have hwn' : (w : ℝ) ≤ n := by exact_mod_cast hwn
  constructor
  · have h : 2 ≤ √(w : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    rw [Real.sqrt_eq_rpow] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hw' (by linarith))
  · rw [Real.rpow_def_of_pos hw'', power]
    calc
      _ = exp (-κ * log n + log w) := by rw [exp_add, Real.exp_log hw'']
      _ ≤ _ := by
        rw [Real.exp_le_exp]
        have hl : d * log w ≤ κ * log n :=
          mul_le_mul hκ (Real.log_le_log hw'' hwn') (Real.log_nonneg hw') (hd.trans hκ)
        linarith
end
end Bounty.Regular82.Pool
namespace Bounty.Regular82.Pool
open Real Filter
open scoped Classical
noncomputable section
variable {C ρ σ M α D ξ : ℝ} {n m : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Blocks (C ρ σ M α D ξ : ℝ) (n : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (R : Set V), Context G R n C ρ σ →
    ∀ W ⊆ R, wide n σ ≤ (W.ncard : ℝ) →
      Block G W (power n α) (D * log n) (power n ξ) (err n M)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem get_blocks (split : SplitLemma) (extract : Extraction)
    (hC : 0 < C) (hρ : 0 < ρ) (hρ' : ρ < 1/4) (hσ : 0 < σ) (hσ' : σ < 1/4)
    (hM : 0 < M) (hα : 0 < α) :
    ∃ D ξ : ℝ, 0 < D ∧ 0 < ξ ∧ ∀ᶠ n : ℕ in atTop, Blocks C ρ σ M α D ξ n := by
  let α₀ := min α (σ/16)
  have hα₀ : 0 < α₀ := by unfold α₀; positivity
  have hα₀' : α₀ < σ/8 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let τ := min α₀ (σ/4)
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : τ ≤ σ/4 := min_le_right _ _
  have ht'' : τ ≤ α₀ := min_le_left _ _
  obtain ⟨D,hD,hsp⟩ := local_splits (τ := fun _ => τ) split hC hρ hρ' hσ hσ'
    (show 0 < M+2 by positivity) (Or.inl ⟨τ,ht,ht',fun _ => rfl⟩)
  let d := D * (1 + log (1 / τ))
  have hd : 0 < d := by
    have h := Real.log_nonneg (show 1 ≤ 1 / τ by rw [le_div_iff₀ ht]; linarith)
    unfold d
    positivity
  obtain ⟨ξ,hξ,hex⟩ := extract ρ σ M α₀ d hρ hρ' hσ hσ' hM hα₀ hα₀' hd
  refine ⟨d,ξ,hd,hξ,?_⟩
  filter_upwards [hsp,hex,error_window hσ' hM,
    power_cost (show 0 < α₀/2 by positivity) (show (0:ℝ) < 3 by norm_num),
    (wide_lim hσ').eventually (eventually_ge_atTop 4),eventually_gt_atTop (1:ℕ)]
    with n h₁ h₂ h₃ h₄ h₅ hn
  intro V _ G R hR W hw hW
  have hwn : W.ncard ≤ n := hR.size ▸ Set.ncard_le_ncard hw
  have hw' : 4 ≤ (W.ncard : ℝ) := h₅.trans hW
  have hs := h₁ G R hR.size hR.rich hR.bound W hw (by rw [hR.size]; exact hW)
  have h₆ := side_compare (κ := α₀/2/2) (d := τ/64) hw' hwn (by positivity)
    (by linarith) (by linarith)
  have h₇ := side_compare (κ := α₀/2/2) (d := τ/16) hw' hwn (by positivity)
    (by linarith) (by linarith)
  obtain ⟨S,T,hS,hT,hdis,h₈,h₉,A,hr,he⟩ := hs.disjoint h₆.1 h₇.1 (exp_pos _).le
  have hc := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ (W.ncard : ℝ) by positivity)
  have hS' : power n (α₀/2) * W.ncard ≤ S.ncard := by linarith [h₆.2]
  have hT' : power n (α₀/2) * W.ncard ≤ T.ncard := by linarith [h₇.2]
  have hr' : RankLE S T A (d * log n) := hr.mono
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by exact_mod_cast hwn)) hd.le)
  have he' : MeanLE G S T A (err n M / 64) := by
    obtain ⟨h₁₀,h₁₁,-⟩ := h₃ W.ncard hW
    have h₁₂ : 9 * err W.ncard (M+2) ≤ err n M / 64 := by
      have hp := pow_le_of_le_one (err_pos n M).le h₁₁ (show (3:ℕ) ≠ 0 by decide)
      linarith [err_pos n M,err_pos W.ncard (M+2)]
    exact le_trans he (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁₂ (by positivity)) (by positivity))
  obtain ⟨X,Y,hX,hY,hx,hy,hN,hE⟩ := h₂ G R W S T A hR.size hR.rich hw hW
    hS hT hdis hS' hT' hr' he'
  have hx' : 2 * (power n α * W.ncard) ≤ 2 * (power n α₀ * W.ncard) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (power_anti hn (min_le_left _ _)) (by positivity)) (by norm_num)
  exact ⟨X,Y,hX.trans hS,hY.trans hT,hdis.mono hX hY,hx'.trans hx,hx'.trans hy,A,
    hr'.restrict hX hY,hN,hE⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Smalls (C ρ σ M : ℝ) (m : ℕ) (α D ξ : ℝ) (n : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (R : Set V), Context G R n C ρ σ →
    ∀ W ⊆ R, wide n σ ≤ power n α * W.ncard →
      Small G W m (power n α) (D * log n) (power n ξ) (err n M)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Small.weaken {V : Type} [Fintype V] {G : SimpleGraph V} {R : Set V}
    {a b r r' ε ε' δ : ℝ} (h : Small G R m a r ε δ)
    (hab : b ≤ a) (hr : r ≤ r') (he : ε ≤ ε') : Small G R m b r' ε' δ := by
  refine Family.mono h (mul_le_mul_of_nonneg_right hab (by positivity)) ?_
  rintro X _ Y _ _ _ _ ⟨A,h₁,h₂,h₃,h₄⟩
  exact ⟨A,h₁.mono hr,h₂.mono he,h₃,h₄⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem get_smalls (hs : ∀ α : ℝ, 0 < α →
      ∃ D ξ : ℝ, 0 < D ∧ 0 < ξ ∧ ∀ᶠ n : ℕ in atTop, Blocks C ρ σ M α D ξ n)
    (hm : m ≤ 3) (hα : 0 < α) :
    ∃ D ξ : ℝ, 0 < D ∧ 0 < ξ ∧ ∀ᶠ n : ℕ in atTop, Smalls C ρ σ M (m+1) α D ξ n := by
  induction m generalizing α with
  | zero =>
    refine ⟨1,1,by norm_num,by norm_num,?_⟩
    filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    intro V _ G R hR W hw hW
    have h := Family.single W (fun X Y => Crossing G X Y (1 * log n) (power n 1) (err n M))
    exact h.mono (mul_le_of_le_one_left (by positivity) (power_le_one hn hα.le))
      (fun _ _ _ _ _ _ _ h => h)
  | succ m ih =>
    obtain ⟨d,ξ,hd,hξ,hb⟩ := hs (α/2) (by positivity)
    let β := min (α/2) (ξ/4)
    have hβ : 0 < β := by unfold β; positivity
    have hβα : β ≤ α/2 := min_le_left _ _
    have hβξ : β ≤ ξ/4 := min_le_right _ _
    obtain ⟨d',ξ',hd',hξ',ht⟩ := ih (by omega) hβ
    let D := max d d'
    let ζ := min ξ' (ξ/4)
    have hz : 0 < ζ := by unfold ζ; positivity
    have hz' : ζ ≤ ξ/4 := min_le_right _ _
    refine ⟨D,ζ,lt_of_lt_of_le hd (le_max_left _ _),hz,?_⟩
    filter_upwards [hb,ht,power_cost hξ (show (0:ℝ) < 2 by norm_num),
      eventually_gt_atTop (1:ℕ)] with n hb' ht' hc hn
    intro V _ G R hR W hw hW
    have hW' := hW.trans (mul_le_of_le_one_left (by positivity) (power_le_one hn hα.le))
    have hw' := (wide_pos hn σ).trans_le hW'
    have hl := Real.log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast hn.le)
    have hblock : Block G W (power n (α/2)) (D * log n) (power n ξ) (err n M) := by
      obtain ⟨S,T,hS,hT,hdis,h₁,h₂,A,hr,he⟩ := hb' G R hR W hw hW'
      exact ⟨S,T,hS,hT,hdis,h₁,h₂,A,hr.mono
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hl),he⟩
    have hloss : power n α ≤ power n β * power n (α/2) := by
      rw [← power_add]
      exact power_anti hn (by linarith)
    have hcost : 2 * power n ξ ≤ power n ζ * power n β := by
      rw [← power_add]
      exact hc.trans (power_anti hn (by linarith))
    refine Small.weaken (hblock.extend hm (power_pos _ _) (power_pos n β)
      (power_le_one hn hβ.le) hw' (err_pos _ _) (power_pos _ _).le (power_pos _ _).le
      hcost ?_) hloss le_rfl le_rfl
    intro U hU hu
    have hu' : wide n σ ≤ power n β * U.ncard := by
      refine hW.trans ((mul_le_mul_of_nonneg_right hloss (by positivity)).trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hu (power_pos _ _).le
    exact (ht' G R hR U (hU.trans hw) hu').weaken le_rfl
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hl) (power_anti hn (min_le_left _ _))
end
end Bounty.Regular82.Pool
end SourcePoolFour
