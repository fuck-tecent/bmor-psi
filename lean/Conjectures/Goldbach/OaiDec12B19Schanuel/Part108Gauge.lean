import Conjectures.Goldbach.OaiDec12B19Schanuel.Part010Upgrade
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part015Protocol
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part037Gram
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part092AxialTests
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part099SwitchBound

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.TensorCost
section

section
noncomputable section

open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost

open Presentation Tensor Tensor.Flat
open scoped Classical

variable {X Y : Type}

def size (X : Type) [Fintype X] : ℝ := Real.log (Fintype.card X)

def charge (v : Profile) (L : Layout Plane X) (T : X → ℂ) := Real.log (v.ρ L T)

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
variable {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}

lemma size_prod : size (X × Y) = size X + size Y := by
  unfold size
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

@[simp] lemma size_unit : size Unit = 0 := by simp [size]

lemma charge_le (v : Profile) (h : L.Res T M U) (hne : U ≠ 0) :
    charge v M U ≤ charge v L T :=
  Real.log_le_log (zero_lt_one.trans_le (v.one_le _ hne)) (v.mono h)

lemma charge_mul (v : Profile) (L : Layout Plane X) (M : Layout Plane Y)
    (hT : T ≠ 0) (hU : U ≠ 0) :
    charge v (L.prod M) (tmul T U) = charge v L T + charge v M U := by
  unfold charge
  rw [v.mul, Real.log_mul
    (zero_lt_one.trans_le (v.one_le _ hT)).ne' (zero_lt_one.trans_le (v.one_le _ hU)).ne']

variable {v : Profile}

lemma charge_mix {S : Type} (hc : Score.Conic v) (N : Layout S X) (T : X → ℂ)
    (p q : S → Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    charge v (N.map (fun i => a • p i + b • q i)) T ≤
      a * charge v (N.map p) T + b * charge v (N.map q) T := by
  simp_rw [charge, Score.logρ_eq, ← mul_assoc]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (hc _ _ _ _ ha hb) (Real.log_pos (by norm_num)).le

open Filter Topology

def net (v : Profile) (s : Side) (t : Tile X) (h : ℝ) :=
  charge v (t.gen.portLayout.scene (s.hub h) X) (ThermalPrice.vec t.gen.mat) - h * size X + t.pay

def income (v : Profile) (s : Side) (t : Tile X) := t.gen.coldVolume v s 0 + t.pay

lemma tendsto_net (hv : v.Tight) (s : Side) (t : Tile X) :
    Tendsto (net v s t) atTop (𝓝 (income v s t)) := by
  apply Tendsto.add_const
  refine (t.gen.tendsto_coldVolume hv (.zero _) s).congr (fun h => ?_)
  exact congrArg (· - h * size X) (Score.fee_plain ..)

lemma balanced_iff (hv : v.Tight) (t : Tile X) :
    t.Balanced v ↔ ∀ s, income v s t = 0 :=
  ⟨fun h s => tendsto_nhds_unique (tendsto_net hv s t) (h s),
   fun h s => (h s) ▸ tendsto_net hv s t⟩

lemma Prints.income_le (hv : v.Tight) (s : Side) {t u : Tile X} (h : Prints t u) :
    income v s u ≤ income v s t := by
  refine le_of_tendsto_of_tendsto' (tendsto_net hv s u) (tendsto_net hv s t)
    fun z => add_le_add (sub_le_sub ?_ le_rfl) h.1.symm.le
  exact charge_le v (h.res _) u.gen.vec_ne

lemma income_prod (hv : v.Tight) (s : Side) (t : Tile X) (u : Tile Y) :
    income v s (t.prod u) = income v s t + income v s u := by
  refine tendsto_nhds_unique (tendsto_net hv s _)
    (((tendsto_net hv s t).add (tendsto_net hv s u)).congr
      (fun h => ?_))
  let z := s.hub h
  have e : charge v ((t.prod u).gen.portLayout.scene z (X × Y)) (ThermalPrice.vec (t.prod u).gen.mat) =
      charge v (t.gen.portLayout.scene z X) (ThermalPrice.vec t.gen.mat) +
      charge v (u.gen.portLayout.scene z Y) (ThermalPrice.vec u.gen.mat) := by
    rw [← charge_mul _ _ _ t.gen.vec_ne u.gen.vec_ne]
    change charge v (((t.gen.portLayout.prod u.gen.portLayout)).scene _ _) _ = _
    rw [PortLayout.scene, PortLayout.prod_bank]
    refine congrArg Real.log (v.equiv (Equiv.prodProdProdComm ..) ?_ (fun _ => rfl))
    exact fun _ _ _ p =>
      ⟨⟨fun h => (congrArg (@Prod.fst X Y) (p.1 h)), p.2.1⟩,
       ⟨fun h => (congrArg (@Prod.snd X Y) (p.1 h)), p.2.2⟩⟩
  unfold z at e
  unfold net
  rw [e, size_prod, show (t.prod u).pay = t.pay + u.pay from rfl]
  ring

lemma income_rows (hv : v.Tight) (s : Side) (t : Tile X) (e : Y ≃ X) :
    income v s (t.rows e) = income v s t := by
  refine tendsto_nhds_unique (tendsto_net hv s _)
    ((tendsto_net hv s t).congr fun h => ?_)
  unfold net size
  rw [Fintype.card_congr e]
  symm
  refine congrArg (fun r => Real.log r - h * size X + t.pay)
    (v.equiv (e.prodCongr (.refl _)) ?_ fun _ => rfl)
  exact fun _ _ _ p => ⟨fun h => congrArg e (p.1 h), p.2⟩

lemma income_beside (hv : v.Tight) (s : Side) (t : Tile X) (u : Tile Unit) :
    income v s (t.beside u) = income v s t + income v s u := by
  rw [Tile.beside, income_rows hv, income_prod hv]

omit [Nonempty X] in
lemma income_wing (s : Side) (t : Tile X) (c : Config X) :
    income v s (t.wing c) = income v s t :=
  by
    simp [income, Tile.wing, Tile.push]
    exact Gen.coldVolume_push _ _ (.zero _) _ _ _

structure Coupon (v : Profile) (R : ℝ) (t : Tile Unit) : Prop where
  zero : ∀ s, income v s t = 0
  uniform : t.Uniform
  small : t.rad ≤ R

variable {R : ℝ}

lemma Coupon.beside (hv : v.Tight) {t u : Tile Unit}
    (h : Coupon v R t) (k : Coupon v R u) : Coupon v R (t.beside u) :=
  ⟨fun s => by rw [income_beside hv, h.zero, k.zero, add_zero],
    beside_uniform h.uniform k.uniform, small_prod h.small k.small⟩

/-- Certification of generation with zero-income auxiliary resources. -/
def Supply (v : Profile) (R : ℝ) (t p : Tile X) :=
  ∃ w, Coupon v R w ∧ Prints (t.beside w) p

variable {t p : Tile X}

omit [Fintype X] [Nonempty X] in
lemma Supply.more (h : Supply v R t p) {q : Tile X} (k : Prints p q) :
    Supply v R t q := by
  obtain ⟨w,a,b⟩ := h
  exact ⟨w,a,b.trans k⟩

omit [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] in
lemma Supply.prod (hv : v.Tight) (h : Supply v R t p) {u q : Tile Y} (k : Supply v R u q) :
    Supply v R (t.prod u) (p.prod q) := by
  obtain ⟨w,a,b⟩ := h
  obtain ⟨w',a',b'⟩ := k
  exact ⟨_, a.beside hv a', (Prints.zip ..).trans (b.prod b')⟩

omit [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] in
lemma Supply.rows (h : Supply v R t p) (e : Y ≃ X) :
    Supply v R (t.rows e) (p.rows e) := by
  obtain ⟨w,a,b⟩ := h
  exact ⟨w,a,b.rows e⟩

lemma Supply.income_le (hv : v.Tight) (s : Side) (h : Supply v R t p) :
    income v s p ≤ income v s t := by
  obtain ⟨w,a,b⟩ := h
  simpa [income_beside hv, a.zero] using b.income_le hv s

lemma Supply.covers (hv : v.Tight) (h : Supply v R t p)
    (tight : ∀ s, income v s p = 0) (uniform : p.Uniform) (small : p.rad ≤ R) :
    Tile.Covers v R p t := by
  obtain ⟨w,a,b⟩ := h
  exact ⟨(balanced_iff hv p).mpr tight, uniform, small, w, (balanced_iff hv w).mpr a.zero,
    a.uniform, a.small, b.made⟩

/-! MidpointBound convexity of income for any patch. -/

lemma mix_fst (x : Legs) : mix 0 x = x.1 := by simp [mix]

lemma mix_snd (x : Legs) : mix 1 x = x.2 := by simp [mix]

lemma mix_mid (x : Legs) : mix (1/2) x = (x.1+x.2)/2 := by unfold mix; ring

lemma mix_diag (t x : ℝ) : mix t (x,x) = x := by simp only [mix]; ring

lemma mix_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {a b : Legs} (h : a ≤ b) :
    mix t a ≤ mix t b := add_le_add (mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr ht.2))

    (mul_le_mul_of_nonneg_left h.2 ht.1)

lemma mix_bound {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {a : Legs} (h : BoundedLegs R a) :
    |mix t a| ≤ R :=
  abs_le.mpr ⟨(mix_diag t (-R)).symm.trans_le
    (mix_le ht ⟨(abs_le.mp h.1).1, (abs_le.mp h.2).1⟩),
    (mix_diag t R).le.trans' (mix_le ht ⟨(abs_le.mp h.1).2, (abs_le.mp h.2).2⟩)⟩

lemma income_mid (hv : v.Tight) (hc : Score.Conic v) (s : Side) (q : Patch X) :
    income v s (q.tile (1/2)) ≤ (income v s (q.tile 0) + income v s (q.tile 1)) / 2 := by
  refine le_of_tendsto_of_tendsto' (tendsto_net hv s _)
    (((tendsto_net hv s _).add (tendsto_net hv s _)).div_const 2) fun h => ?_
  let F (r : ℝ) (i : Option Legs) := i.elim (s.hub h) (wall ∘ mix r)
  let B := (Layout.atom (none : Option Legs) X).prod (q.net.map some)
  have e (r : ℝ) :
      net v s (q.tile r) h =
        charge v (B.map (F r)) (ThermalPrice.vec q.mat) - h * size X + mix r q.pay := by
    unfold B
    rw [Layout.map_prod, Layout.map_atom, ← Layout.map_comp,
      show F r ∘ some = wall ∘ mix r from rfl, Layout.map_comp]
    rfl
  have j : (fun i => (1/2 : ℝ) • F 0 i + (1/2 : ℝ) • F 1 i) = F (1/2) := by
    funext i
    cases i with
    | none => simp [F, ← add_smul]; norm_num
    | some i =>
      ext k
      fin_cases k <;> simp [F, mix]
      norm_num
  have hh : (0 : ℝ) ≤ 1/2 := by norm_num
  have g := charge_mix hc B (ThermalPrice.vec q.mat) (F 0) (F 1) hh hh
  rw [j] at g
  rw [e, e, e, mix_fst, mix_snd, mix_mid]
  linarith only [g]

/-! ## Exact price for arbitrary presentations of copy tensors -/

variable {I : Type} [Fintype I] [Nonempty I]

lemma relabel_draw (v : Profile) (f : I → X) (g : I → Y)
    (h : ∀ a i j, L.rel a (f i) (f j) → M.rel a (g i) (g j)) :
    charge v M (draw g 1) ≤ charge v L (draw f 1) := by
  have factors (a : Plane) : Function.FactorsThrough (M.coord a ∘ g) (L.coord a ∘ f) := by
    intro i j
    simpa using h a i j
  let e (a : Plane) := Function.extend (L.coord a ∘ f) (M.coord a ∘ g) (Classical.arbitrary _)
  let p x := M.legEquiv.symm fun a => e a (L.coord a x)
  have coord a x : M.coord a (p x) = e a (L.coord a x) := congrFun (M.legEquiv.apply_symm_apply _) a
  refine charge_le v (send p ?_ ?_) (draw_one_ne _)
  · intro a x y hxy
    rw [← Layout.coord_eq_iff] at hxy ⊢
    rw [coord, coord, hxy]
  · have get i : p (f i) = g i := by
      apply M.separate
      intro a
      rw [← Layout.coord_eq_iff, coord]
      exact (factors a).extend_apply _ i
    intro k
    rw [read_emit, read_emit]
    simp [get]

lemma charge_copy' (v : Profile) (s : Finset Plane) (hs : s.Nonempty) (f : I → X)
    (h : ∀ a i j, L.rel a (f i) (f j) ↔ (a ∈ s → i = j)) :
    charge v L (draw f 1) = v.overhead s * size I := by
  have := hs.to_subtype
  let g (i : I) (_ : s) := i
  have rel (a : Plane) (i j : I) :
      L.rel a (f i) (f j) ↔ (sh s I).rel a (g i) (g j) := by
    rw [h]
    constructor
    · exact fun h b hb => h (hb.symm ▸ b.property)
    · exact fun h ha => h ⟨a,ha⟩ rfl
  have emit : draw g 1 = shared s I ℂ := by
    apply read_ext
    intro k
    rw [read_emit]
    exact (Layout.sum_shared_mul k).symm
  calc
    _ = charge v (sh s I) (draw g 1) := le_antisymm
          (relabel_draw v g f (fun _ _ _ => (rel ..).mpr))
          (relabel_draw v f g (fun _ _ _ => (rel ..).mp))
    _ = _ := by
      rw [charge, emit, v.sh_eq_exp, Real.log_rpow (by norm_num), mul_assoc]
      congr 1
      simp [bits, size]
      exact div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne'

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.SingleMask
section

/-!
# Supplying a single mask

Includes the copy tensors
for curtain and coupons.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost

open Presentation Tensor Tensor.Flat
open scoped Classical

variable {X Y : Type}

variable {v : Profile} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

lemma charge_copy (hv : v.Tight) {L : Layout Plane Y} (s : Finset Plane) (hs : s.Nonempty)
    (f : X → Y) (h : ∀ p i j, L.rel p (f i) (f j) ↔ (p ∈ s → i = j)) :
    charge v L (draw f 1) = Tensor.Flat.width s * size X := by
  rw [charge_copy' _ _ hs f h, hv.overhead]

variable {a b e f R : ℝ}

lemma span (s : Finset ℝ) (ha : a ∈ s) (hb : b ∈ s)
    (h : ∀ x ∈ s, a ≤ x ∧ x ≤ b) : Tensor.Flat.width (s.image wall) = b - a := by
  have hs : s.Nonempty := ⟨_,ha⟩
  rw [width_wall hs]
  congr 1
  · exact le_antisymm (h _ (s.max'_mem hs)).2 (s.le_max' _ hb)
  · exact le_antisymm (s.min'_le _ ha) (h _ (s.min'_mem hs)).1

variable (X)
open Filter Topology

lemma curtain_income (hv : v.Tight) (side : Side) (hab : a ≤ b) :
    income v side (Tile.curtain X a b) = 0 := by
  let s : Finset ℝ := {a,b}
  have hs : s.Nonempty := by simp [s]
  have W := span (a := a) (b := b) s (by simp [s]) (by simp [s]) (by simp [s,hab])
  let t := Tile.curtain X a b
  have pay : Tensor.Flat.width (s.image wall) / 2 * size X + t.pay = 0 := by rw [W]; exact add_neg_cancel _
  refine tendsto_nhds_unique (tendsto_net hv _ _) ?_
  rw [← pay]
  refine (((side.tends_hub_width hs).mul_const _).add_const _).congr fun h => ?_
  let pick (x : X) := (x,x,x)
  have vec : ThermalPrice.vec t.gen.mat = draw pick 1 := by
    apply read_ext
    intro g
    unfold t
    erw [read_vec, read_emit]
    exact Finset.sum_congr rfl (fun x _ => read_curtain a b x _)

  change _ = net v side t _
  rw [net, vec, sub_mul,
    charge_copy hv (insert (side.hub h) (s.image wall)) (by simp) pick]
  intro p i j
  change ((Layout.atom _ _).prod (((PortLayout.atom a X).prod (PortLayout.atom b X)).bank)).rel _ _ _ ↔ _
  rw [PortLayout.prod_bank, PortLayout.atom_bank, PortLayout.atom_bank]
  simp [pick, s, or_imp]

variable {X} (c : Config X)

lemma signed_income (hv : v.Tight) (side : Side) (a b : ℝ) :
    income v side (Tile.signed c a b) = 0 := by
  rw [Tile.signed]
  split
  · exact curtain_income X hv side (by assumption)
  · rename_i h
    rw [income_wing, curtain_income X hv side (le_of_not_ge h)]

/-! **Tapped coupon**: shared four times on [a,b]. -/
variable (X)

def digitPhase (a b e f : ℝ) : Tile Unit where
  gen :=
    { portLayout := (PortLayout.atom a X).prod ((PortLayout.atom b X).prod
        ((PortLayout.atom e X).prod (PortLayout.atom f X)))
      mat := Matrix.of fun _ => draw (fun x => (x,x,x,x)) 1
      surj := surj_unit (draw_one_ne _) }
  pay := -((b-a) * size X)

lemma read_spool (a b e f : ℝ) (g) :
    read ((digitPhase X a b e f).gen.mat ()) g = ∑ x, g (x,x,x,x) :=
  read_emit _ _

lemma coupon_spool (hv : v.Tight)
    (ha : -R ≤ a) (hb : b ≤ R) (he : a ≤ e ∧ e ≤ b) (hf : a ≤ f ∧ f ≤ b) :
    Coupon v R (digitPhase X a b e f) := by
  have hab := he.1.trans he.2
  constructor
  · let s : Finset ℝ := {a,b,e,f}
    have hs : s.Nonempty := by simp [s]
    have W := span (a := a) (b := b) s (by simp [s]) (by simp [s]) (by simp [s,hab,he,hf])
    let pick (x : X) := ((),x,x,x,x)
    have vec : ThermalPrice.vec (digitPhase X a b e f).gen.mat = draw pick 1 := by
      apply read_ext
      intro g
      rw [read_vec, Fintype.sum_unique]
      exact (read_spool ..).trans (read_emit ..).symm
    intro side
    refine tendsto_nhds_unique (tendsto_net hv _ _) (tendsto_const_nhds.congr fun h => ?_)
    rw [net, vec]
    erw [charge_copy hv _ (hs.image wall) pick, W, size_unit, mul_zero, sub_zero]
    · exact (add_neg_cancel _).symm
    · intro p i j
      simp [PortLayout.scene, digitPhase, PortLayout.prod_bank, PortLayout.atom_bank, pick, s, or_imp]
  · refine fixed_uniform (fun σ x i => draw_alg _ σ ?_ _)
    simp
  · exact small_prod (small_atom (abs_le.mpr ⟨ha,hab.trans hb⟩)) (small_prod
      (small_atom (abs_le.mpr ⟨ha.trans hab,hb⟩)) (small_prod
      (small_atom (abs_le.mpr ⟨ha.trans he.1,he.2.trans hb⟩))
      (small_atom (abs_le.mpr ⟨ha.trans hf.1,hf.2.trans hb⟩))))

/-! ## Single mask with a spare tap per frequency -/

abbrev Tap (X : Type) := X × X × X
abbrev Port (X : Type) := Tap X × Tap X

def tri {S : Type} (a b e : S) : Layout S (Tap X) :=
  (Layout.atom a X).prod ((Layout.atom b X).prod (Layout.atom e X))

def web {S : Type} (lo hi a b e f : S) : Layout S (Port X) :=
  (tri X lo a e).prod (tri X b hi f)

abbrev wiring (R a b e f : ℝ) : PortLayout :=
  ((PortLayout.atom (-R) X).prod ((PortLayout.atom a X).prod (PortLayout.atom e X))).prod
    ((PortLayout.atom b X).prod ((PortLayout.atom R X).prod (PortLayout.atom f X)))

def pay (R a b : ℝ) := -((2*R + (a-b)/2) * size X)

variable {X}

def post (i j : X) : Port X := ((i,i,i),(j,j,j))

def face : Matrix X (Port X) ℂ :=
  Matrix.of fun x => draw (Function.uncurry post) (fun p => c.phase x (c.xor p.1 p.2))

lemma face_surj : Surj (face c) := by
  refine phase_sub_surj c (fun i => Function.uncurry post (i,dark c)) ?_
  intro x i
  rw [face, Matrix.of_apply, draw_at]
  · simp
  · rintro ⟨_,_⟩ ⟨_,_⟩
    simp [post]

def spare (R a b e f : ℝ) : Tile X :=
  ⟨⟨wiring X R a b e f, face c, face_surj c⟩, pay X R a b⟩

omit [Nonempty X] in
lemma read_face (x : X) (g) :
    read (face c x) g = ∑ i, ∑ j, c.phase x (c.xor i j) * g (post i j) := by
  change read (draw _ _) _ = _
  rw [read_draw, Fintype.sum_prod_type]
  rfl

lemma read_spare (R a b e f : ℝ) (x : X) (g) :
    read ((spare c R a b e f).gen.mat x) g =
      ∑ i, ∑ j, c.phase x (c.xor i j) * g (post i j) :=
  read_face ..

/-! ## Printing -/

def snip (z : X × X × X × X) : Tap X := (z.1, z.2.1, z.2.2.1)

lemma spare_pos (hv : v.Tight)
    (hab : a ≤ b) (he : -R ≤ e ∧ e ≤ a) (hf : b ≤ f ∧ f ≤ R) :
    Supply v R (Tile.signed c a b) (spare c R a b e f) := by
  rw [Tile.signed, ite_eq_left hab]
  refine ⟨_, Coupon.beside hv
    (coupon_spool X hv le_rfl (hab.trans (hf.1.trans hf.2)) he he)
    (coupon_spool X hv (he.1.trans (he.2.trans hab)) le_rfl hf hf), ?_⟩
  refine ⟨?_, (fun z => (snip z.2.1, snip z.2.2)), (fun z =>
    c.phase z.1.1 z.2.1.2.1 * c.phase z.1.2 z.2.2.1), ?_, ?_, ?_⟩
  · simp only [Tile.beside, Tile.rows, Tile.prod, Tile.curtain, digitPhase, spare, pay, size]
    ring
  · rintro _ _ _ ⟨_, ⟨i,j,k,_⟩, l,m,n,_⟩
    exact ⟨⟨i,j,k⟩, l,m,n⟩
  · refine Layout.Pure.mul (Layout.At.pure (s := a) ?_) (Layout.At.pure (s := b) ?_)
    · exact fun _ _ h => congrArg₂ c.phase (h.1.1 rfl) (h.2.1.2.1 rfl)
    · exact fun _ _ h => congrArg₂ c.phase (h.1.2 rfl) (h.2.2.1 rfl)
  · intro x g
    rw [read_beside, read_curtain, read_beside, read_spool, read_spare]
    simp_rw [read_spool, Config.phase_xor']
    rfl

def stitch (z i j : X) : ℂ :=
  if z = c.xor i j then Real.sqrt (Fintype.card X) else (0 : ℂ)

lemma sum_stitch (x : X) (g : X → X → X → ℂ) :
    (∑ z, (c.phase x z / Real.sqrt (Fintype.card X)) *
      ∑ i, ∑ j, stitch c z i j * g z i j) =
      ∑ i, ∑ j, c.phase x (c.xor i j) * g (c.xor i j) i j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have h : (Real.sqrt (Fintype.card X) : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt (Fintype.card X) ≠ 0 by positivity)
  simp [stitch, ← mul_assoc, div_mul_cancel₀ _ h]

/-- With extra top tap. -/
lemma spare_top (hv : v.Tight)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hf : b ≤ f ∧ f ≤ R) :
    Supply v R (Tile.signed c a b) (spare c R a b a f) := by
  rw [abs_le] at ha hb
  by_cases hab : a ≤ b
  · exact spare_pos c hv hab ⟨ha.1,le_rfl⟩ hf
  rw [Tile.signed, ite_eq_right hab]
  refine ⟨_, Coupon.beside hv
    (coupon_spool X hv le_rfl hb.2 ⟨hb.1,le_rfl⟩ ⟨hb.1,le_rfl⟩)
    (coupon_spool X hv hb.1 le_rfl hf ⟨le_of_not_ge hab,ha.2⟩), ?_⟩
  refine ⟨?_, (fun z =>
    let i := c.xor z.1.2 z.2.2.2.2.2
    ((z.2.1.1,i,i),snip z.2.2)),
    (fun z => stitch c z.1.1 z.2.1.2.1 z.2.2.1), ?_, ?_, ?_⟩
  · simp only [Tile.beside, Tile.rows, Tile.prod, Tile.wing, Tile.push, Tile.curtain,
      digitPhase, spare, pay, size]
    ring
  · rintro _ _ _ ⟨⟨_,z⟩, ⟨i,_⟩, j,k,l,m⟩
    exact ⟨⟨i, (fun h => congrArg₂ c.xor (z h) (m h)), (fun h => congrArg₂ c.xor (z h) (m h))⟩,
      j,k,l⟩
  · refine Layout.At.pure (s := b) ?_
    intro _ _ h
    exact congr (congrArg₂ (stitch c) (h.1.1 rfl) (h.2.1.2.1 rfl)) (h.2.2.1 rfl)
  · intro x g
    rw [read_beside, read_curtain_wing, read_spare]
    conv_lhs =>
      arg 2; ext z; rhs
      erw [read_beside, read_spool]
      arg 2; ext i
      erw [read_spool]
    refine (sum_stitch c x (fun z i j =>
      g ((i, c.xor z j, c.xor z j),(j,j,j)))).trans ?_
    simp only [xor_xor', post]

/-- With extra bottom tap. -/
lemma spare_bot (hv : v.Tight)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (he : -R ≤ e ∧ e ≤ a) :
    Supply v R (Tile.signed c a b) (spare c R a b e b) := by
  rw [abs_le] at ha hb
  by_cases hab : a ≤ b
  · exact spare_pos c hv hab he ⟨le_rfl,hb.2⟩
  rw [Tile.signed, ite_eq_right hab]
  refine ⟨_, Coupon.beside hv
    (coupon_spool X hv le_rfl ha.2 he ⟨hb.1,le_of_not_ge hab⟩)
    (coupon_spool X hv ha.1 le_rfl ⟨le_rfl,ha.2⟩ ⟨le_rfl,ha.2⟩), ?_⟩
  refine ⟨?_, (fun z =>
    let j := c.xor z.2.1.2.2.2 z.1.1
    (snip z.2.1,(j,z.2.2.2.1,j))),
    (fun z => stitch c z.1.2 z.2.1.2.1 z.2.2.1), ?_, ?_, ?_⟩
  · simp only [Tile.beside, Tile.rows, Tile.prod, Tile.wing, Tile.push, Tile.curtain,
      digitPhase, spare, pay, size]
    ring
  · rintro _ _ _ ⟨⟨z,_⟩, ⟨i,k,l,m⟩, _,j,_⟩
    exact ⟨⟨i,k,l⟩, (fun h => congrArg₂ c.xor (m h) (z h)), j,
      (fun h => congrArg₂ c.xor (m h) (z h))⟩
  · refine Layout.At.pure (s := a) ?_
    intro _ _ h
    exact congr (congrArg₂ (stitch c) (h.1.2 rfl) (h.2.1.2.1 rfl)) (h.2.2.1 rfl)
  · intro x g
    rw [read_beside, read_curtain_wing, read_spare]
    conv_lhs =>
      arg 2; ext z; rhs
      erw [read_beside, read_spool]
      arg 2; ext i
      erw [read_spool]
    refine (sum_stitch c x (fun z i j =>
      g ((i,i,i),(c.xor i z, j, c.xor i z)))).trans ?_
    simp only [Config.xor_xor, post]

/-! ## The single patch -/

abbrev solo (R a b : ℝ) : Tile X := spare c R a b a b

lemma solo_supply (hv : v.Tight) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    Supply v R (Tile.signed c a b) (solo c R a b) :=
  spare_top c hv ha hb ⟨le_rfl,(abs_le.mp hb).2⟩

lemma solo_uniform (R a b : ℝ) : (solo c R a b).Uniform := by
  refine fixed_uniform (fun σ x i => draw_alg _ σ (fun _ => phase_alg c ..) _)

/-- PortLayout of solo patch, reusable in crossing. -/
abbrev ground (X : Type) [Fintype X] [Nonempty X] (R a b : ℝ) : PortLayout :=
  wiring X R a b a b

lemma small_ground (ha : |a| ≤ R) (hb : |b| ≤ R) : (ground X R a b).rad ≤ R := by
  have h : |R| ≤ R := (abs_of_nonneg ((abs_nonneg _).trans ha)).le
  have h' : |-R| ≤ R := (abs_neg _).trans_le h
  exact small_prod
    (small_prod (small_atom h') (small_prod (small_atom ha) (small_atom ha)))
    (small_prod (small_atom hb) (small_prod (small_atom h) (small_atom hb)))

/-- Affine layout. -/
def groundLeg (X : Type) (R : ℝ) (a b : Legs) : Layout Legs (Port X) :=
  web X (-R,-R) (R,R) a b a b

lemma ground_map (R : ℝ) (a b : Legs) (t : ℝ) :
    (groundLeg X R a b).map (mix t) = (ground X R (mix t a) (mix t b)).net := by
  simp only [groundLeg, web, tri, Layout.map_prod, Layout.map_atom, mix_diag]


def single (R : ℝ) (a b : Legs) : Patch X where
  port := Port X
  net := groundLeg X R a b
  mat := face c
  surj := face_surj c
  pay := (pay X R a.1 b.1, pay X R a.2 b.2)

lemma single_tile (R : ℝ) (a b : Legs) (t : ℝ) :
    (single c R a b).tile t = solo c R (mix t a) (mix t b) := by
  simp only [single, Patch.tile]
  rw [ground_map,
    show mix t (pay X R a.1 b.1, pay X R a.2 b.2) =
      pay X R (mix t a) (mix t b) from by simp only [mix, pay]; ring]
  rfl

lemma solo_small (ha : |a| ≤ R) (hb : |b| ≤ R) : (solo c R a b).rad ≤ R := by
  have eq : (solo c R a b).gen.portLayout = ground X R a b := rfl
  rw [Tile.rad, eq]
  exact small_ground ha hb

lemma solo_income_le (hv : v.Tight) (side : Side) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    income v side (solo c R a b) ≤ 0 :=
  ((solo_supply c hv ha hb).income_le hv side).trans_eq (signed_income c hv side a b)

lemma solo_income_of_center (hv : v.Tight) (hc : Score.Conic v) (side : Side)
    (center : 0 ≤ income v side (solo c R 0 0)) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    income v side (solo c R a b) = 0 := by
  have mid := income_mid hv hc side (single c R (a,-a) (b,-b))
  rw [single_tile, single_tile, single_tile, mix_fst, mix_fst, mix_snd, mix_snd,
    mix_mid, mix_mid] at mid
  simp only [add_neg_cancel, zero_div] at mid
  have mirror := solo_income_le c hv side ((abs_neg a).trans_le ha) ((abs_neg b).trans_le hb)
  refine le_antisymm (solo_income_le c hv side ha hb) ?_
  linarith only [mid, mirror, center]

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.FourPoles
section

/-!
# Four poles price a mask

This provides the lower bound
in single-mask pricing.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost

open Presentation Tensor Tensor.Flat
open scoped Classical

variable {X Y : Type}

namespace Pole

abbrev Pair (X : Type) := X × X
abbrev Row (X : Type) := Pair X × Pair X
abbrev Table (X : Type) := Row X × Row X

variable (c : Config X)

/-- At each corner one frequency plus the common additive checksum. -/
def sendTo (p : X × X) : Table X :=
  let k := c.xor p.1 p.2
  (((p.1,k),(p.1,k)), ((p.2,k),(p.2,k)))

def table [Fintype X] : Table X → ℂ := draw (sendTo c) 1

variable (X) {S : Type}

def corner (a b : S) : Layout S (Pair X) :=
  (Layout.atom a X).prod (Layout.atom b X)

def line (a b m n : S) : Layout S (Row X) :=
  (corner X a b).prod (corner X m n)

def ends (p : Plane) (r : ℝ) : Layout Plane (Row X) :=
  line X (wall r) (wall r) (p + wall r) (p + wall r)

def target (p : Plane) (r : ℝ) : Layout Plane (Table X) :=
  (ends X p (-r)).prod (ends X p r)

def input (p : Plane) (R : ℝ) : Layout Plane (Table X) :=
  (line X (wall (-R)) (wall 0) (wall (-R)) p).prod
    (line X (wall R) (wall 0) (wall R) p)

def step (p : Plane) (d r : ℝ) : Layout Plane (Row X) :=
  line X (wall d) (wall r) (p + wall d) (wall r)

def base (p : Plane) (d r : ℝ) : Layout Plane (Table X) :=
  (step X p (-d) (-r)).prod (step X p d r)

def both (p : Plane) (R d r : ℝ) : Layout (Plane × Plane) (Row X) :=
  line X (wall R, wall d) (wall 0, wall r) (wall R, p + wall d) (p, wall r)

lemma add_wall (a b : ℝ) : wall a + wall b = wall (a+b) := by
  ext i
  fin_cases i <;> simp

lemma both_sum (p : Plane) (R d r : ℝ) (h : R+d=r) :
    (both X p R d r).map (fun z => z.1 + z.2) = ends X p r := by
  simp [both, line, corner, ends, add_left_comm (wall R) p, add_wall, h]

variable {X} [Fintype X] [Nonempty X] {v : Profile}

lemma price_mix (hc : Score.Conic v) (p : Plane) (R d : ℝ) :
    charge v (target X p (R+d)) (table c) ≤
      charge v (input X p R) (table c) + charge v (base X p d (R+d)) (table c) := by
  have h := charge_mix hc
    ((both X p (-R) (-d) (-(R+d))).prod (both X p R d (R+d)))
    (table c) Prod.fst Prod.snd zero_le_one zero_le_one
  simp only [one_smul, one_mul, Layout.map_prod] at h
  rw [both_sum _ _ _ _ _ (by ring), both_sum _ _ _ _ _ rfl] at h
  simp only [both, line, corner, Layout.map_prod, Layout.map_atom] at h
  exact h

lemma table_ne : table c ≠ 0 := draw_one_ne _

/-! ## Target corners -/

omit [Fintype X] [Nonempty X] in
lemma decode₁ (q q' : X × X) :
    (q.1 = q'.1 ∧ c.xor q.1 q.2 = c.xor q'.1 q'.2) ↔ q = q' := by
  refine ⟨fun z => Prod.ext z.1 ?_, by rintro rfl; exact ⟨rfl,rfl⟩⟩
  rw [← c.xor_xor q.1 q.2, z.2, z.1, c.xor_xor]

omit [Fintype X] [Nonempty X] in
lemma decode₂ (q q' : X × X) :
    (q.2 = q'.2 ∧ c.xor q.1 q.2 = c.xor q'.1 q'.2) ↔ q = q' := by
  rw [c.xor_comm, c.xor_comm q'.1]
  simpa using decode₁ c q.swap q'.swap

open scoped Pointwise in
lemma target_charge (hv : v.Tight) (p : Plane) {r : ℝ} (hr : 0 ≤ r) :
    charge v (target X p r) (table c) = (dist (0 : Plane) p + 2*r) * (2 * size X) := by
  let x : Finset Plane := {0,p}
  let y : Finset Plane := {wall (-r),wall r}
  have hx : x.Nonempty := by simp [x]
  have hy : y.Nonempty := by simp [y]
  rw [table, charge_copy hv _ (hx.add hy) (sendTo c), TensorCost.width_add hx hy]
  · unfold x y
    rw [Cap.width_pair, Cap.width_pair, dist_wall, abs_of_nonpos (by linarith),
      size_prod]
    ring
  · intro z q q'
    simp only [target, ends, line, corner, Layout.rel_prod, Layout.rel_atom, sendTo,
      ← imp_and, decode₁, decode₂]
    simp [Finset.mem_add, x, y]
    simp only [or_imp, eq_comm (b := z)]
    exact and_and_and_comm

/-! ## Input (from the center tile) -/

/-- Center mask in checksum basis, as a matrix. -/
def basis : Matrix X (Port X) ℂ :=
  Matrix.of fun x => draw (Function.uncurry post)
    (fun q => if x = c.xor q.1 q.2 then 1 else 0)

omit [Nonempty X] in
lemma read_basis (x : X) (g) :
    read (basis c x) g =
      ∑ i, ∑ j, if x = c.xor i j then g (post i j) else 0 := by
  change read (draw _ _) _ = _
  rw [read_draw]
  simp [Fintype.sum_prod_type]

omit [Nonempty X] in
lemma face_eq : face c = phaseMat c * basis c := by
  ext x p
  simp only [face, Matrix.mul_apply, phaseMat, basis, Matrix.of_apply, draw, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases e : Function.uncurry post q = p <;> simp [e]

def dispatch (q : X × Port X) : Table X :=
  let i := q.2.1
  let j := q.2.2
  let k := c.xor i.2.1 j.1
  (((i.1,k),(i.1,q.1)), ((j.2.1,k),(j.2.1,q.1)))

lemma input_charge (v : Profile) (p : Plane) (R : ℝ) :
    charge v (input X p R) (table c) ≤
      charge v ((ground X R 0 0).scene p X) (ThermalPrice.vec (face c)) := by
  have e : charge v ((ground X R 0 0).scene p X) (ThermalPrice.vec (face c)) =
      charge v ((ground X R 0 0).scene p X) (ThermalPrice.vec (basis c)) := by
    rw [face_eq, charge, charge, ← Score.rate_plain, ← Score.rate_plain]
    exact congrArg Real.log (Score.rate_rows_unit v p (.zero _)
      (Matrix.mulVec_surjective_iff_isUnit.mp (phase_surj c)) (basis c))
  rw [e]
  refine charge_le v (send (dispatch c) ?_ ?_) (table_ne c)
  · simp only [PortLayout.scene, ground, wiring, PortLayout.prod_bank, PortLayout.atom_bank]
    rintro _ _ _ ⟨k,⟨i,i',_⟩,j',j,_⟩
    exact ⟨⟨⟨i,fun h => congrArg₂ c.xor (i' h) (j' h)⟩,i,k⟩,
      ⟨j,fun h => congrArg₂ c.xor (i' h) (j' h)⟩,j,k⟩
  · intro g
    change read (ThermalPrice.vec (basis c)) (fun q => g (dispatch c q)) = _
    simp only [read_vec, read_basis, table, read_emit, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp
    rfl

/-! ## Base: triangles and wires -/

variable (X)

def trio : Tap X → ℂ := draw (fun x => (x,x,x)) 1

def duo : Pair X → ℂ := draw (fun x => (x,x)) 1

lemma trio_charge (hv : v.Tight) (a b e : Plane) :
    charge v (tri X a b e) (trio X) = perim3 a b e * size X := by
  rw [trio, ← Cap.width_triangle]
  refine charge_copy hv _ (by simp) _ ?_
  simp [tri, or_imp]

lemma duo_charge (hv : v.Tight) (a b : Plane) :
    charge v (corner X a b) (duo X) = dist a b * size X := by
  rw [duo, ← Cap.width_pair]
  refine charge_copy hv _ (by simp) _ ?_
  simp [corner, or_imp]

abbrev Loom (X : Type) := (Tap X × Tap X) × (Pair X × Pair X)

def fabric : Loom X → ℂ :=
  tmul (tmul (trio X) (trio X)) (tmul (duo X) (duo X))

def loom (p : Plane) (d r : ℝ) : Layout Plane (Loom X) :=
  ((tri X (wall (-d)) (p + wall (-d)) (wall d)).prod
    (tri X (wall d) (p + wall d) (wall (-d)))).prod
    ((corner X (wall (-d)) (wall (-r))).prod (corner X (wall d) (wall r)))

variable {X}

def spoolRow (i : Tap X) (k : Pair X) : Row X := ((i.1,k.2),(i.2.1,k.2))

def tie (i j k : X) : ℂ := if k = c.xor i j then 1 else 0

omit [Fintype X] [Nonempty X] in
lemma tie_congr {i j k i' j' k' : X} (hi : i = i') (hj : j = j') (hk : k = k') :
    tie c i j k = tie c i' j' k' := by rw [hi,hj,hk]

omit [Nonempty X] in
lemma base_supply (p : Plane) (d r : ℝ) :
    (loom X p d r).Res (fabric X) (base X p d r) (table c) := by
  refine route _ _
    (fun z => (spoolRow z.1.1 z.2.1, spoolRow z.1.2 z.2.2))
    (fun z => tie c z.1.1.1 z.1.2.2.2 z.2.1.1 * tie c z.1.1.2.2 z.1.2.1 z.2.2.1)
    ?_ ?_ ?_
  · rintro _ _ _ ⟨⟨⟨i,i',_⟩,j,j',_⟩,⟨_,k⟩,_,l⟩
    exact ⟨⟨⟨i,k⟩,i',k⟩, ⟨j,l⟩,j',l⟩
  · refine Layout.Pure.mul (Layout.At.pure (s := wall (-d)) ?_)
      (Layout.At.pure (s := wall d) ?_)
    · exact fun _ _ h => tie_congr c (h.1.1.1 rfl) (h.1.2.2.2 rfl) (h.2.1.1 rfl)
    · exact fun _ _ h => tie_congr c (h.1.1.2.2 rfl) (h.1.2.1 rfl) (h.2.2.1 rfl)
  · intro g
    simp [fabric, read_pair, table, trio, duo, read_emit, tie, Fintype.sum_prod_type]
    rfl

private lemma self_ne {Z : Type} {t : Z → ℂ} (h : t ≠ 0) : tmul t t ≠ 0 := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp h
  exact Function.ne_iff.mpr ⟨(z,z), mul_ne_zero hz hz⟩

private lemma far (p : Plane) (d e : ℝ) :
    dist (p + wall d) (wall e) = dist p (wall (e-d)) := by
  rw [← dist_add_right p (wall (e-d)) (wall d), add_wall, sub_add_cancel]

variable {R d h : ℝ}

lemma base_charge (hv : v.Tight) (side : Side) (hh : 0 ≤ h) (hd : 0 ≤ d) (hR : 0 ≤ R) :
    charge v (base X (side.hub h) d (R+d)) (table c) ≤
      (h + 2*d + Real.sqrt ((2*d)^2 + h^2) + 2*R) * size X := by
  have h₁ : trio X ≠ 0 := draw_one_ne _
  have h₂ : duo X ≠ 0 := draw_one_ne _
  refine (charge_le v (base_supply c _ _ _) (table_ne c)).trans_eq ?_
  rw [loom, fabric, charge_mul _ _ _ (self_ne h₁) (self_ne h₂),
    charge_mul _ _ _ h₁ h₁, charge_mul _ _ _ h₂ h₂]
  have edge (y : ℝ) : dist (wall y) (side.hub h + wall y) = h := by
    rw [dist_comm, far, side.dist_hub_wall, sub_self]
    simp [Real.sqrt_sq hh]
  simp only [trio_charge X hv, duo_charge X hv, perim3, edge]
  simp only [far, side.dist_hub_wall, dist_wall]
  rw [show d - -d = 2*d by ring, show -d - d = -(2*d) by ring,
    show -d - -(R+d) = R by ring, show d - (R+d) = -R by ring,
    abs_neg, abs_neg, abs_of_nonneg hR, abs_of_nonneg (by positivity), neg_sq, add_comm (h^2)]
  ring

lemma center_net_approx (hv : v.Tight) (hc : Score.Conic v)
    (side : Side) (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : 0 ≤ d) :
    -(Real.sqrt ((2*d)^2 + h^2) - 2*d) * size X ≤ net v side (solo c R 0 0) h := by
  have m := (price_mix c hc (side.hub h) R d).trans
    (add_le_add (input_charge c v _ _) (base_charge c hv side hh hd hR))
  rw [target_charge c hv _ (by positivity), ← side.hub_zero,
    side.dist_hub, zero_sub, abs_neg, abs_of_nonneg hh] at m
  change _ ≤ charge v ((ground X R 0 0).scene (side.hub h) X) (ThermalPrice.vec (face c)) -
      h * size X + pay X R 0 0
  unfold pay
  linear_combination m

open Filter

lemma center_net (hv : v.Tight) (hc : Score.Conic v)
    (side : Side) (hh : 0 ≤ h) (hR : 0 ≤ R) : 0 ≤ net v side (solo c R 0 0) h := by
  have e : Tendsto (fun d : ℝ => 2*d) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have m := ((Side.tends_sq h).comp e).neg.mul_const (size X)
  simpa using le_of_tendsto m
    ((eventually_ge_atTop _).mono (fun _ hd => center_net_approx c hv hc side hh hR hd))

lemma center (hv : v.Tight) (hc : Score.Conic v) (side : Side) (hR : 0 ≤ R) :
    0 ≤ income v side (solo c R 0 0) :=
  ge_of_tendsto (tendsto_net hv _ _)
    ((eventually_ge_atTop _).mono (fun _ hh => center_net c hv hc side hh hR))

end Pole

variable [Fintype X] [Nonempty X] {v : Profile} {R a b : ℝ}

lemma solo_income (c : Config X) (hv : v.Tight) (hc : Score.Conic v) (side : Side)
    (ha : |a| ≤ R) (hb : |b| ≤ R) :
    income v side (solo c R a b) = 0 :=
  solo_income_of_center c hv hc side (Pole.center c hv hc side ((abs_nonneg _).trans ha)) ha hb

lemma solo_covers (c : Config X) (hv : v.Tight) (hc : Score.Conic v)
    (ha : |a| ≤ R) (hb : |b| ≤ R) :
    Tile.Covers v R (solo c R a b) (Tile.signed c a b) :=
  (solo_supply c hv ha hb).covers hv (fun side => solo_income c hv hc side ha hb)
    (solo_uniform c R a b) (solo_small c ha hb)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Frequency
section

/-!
# GHZ painting

Conclusion `GHZ.paint` providing the single and crossing patches at
exact cost for cold template geometry.

Here we assemble the crossing patch by triangular changes of frequency
on the two sides, using spare taps in the mask supplies. Writes of the
same patch from both sides are local; at the interface we recover a
pair of ordinary masks, giving exact price; then interpolate.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost

open Presentation Tensor Tensor.Flat
open scoped Classical

variable {X Y : Type}

variable (c : Config X)

abbrev Freq (X : Type) := X × X × X × X

def stamp (z : Freq X) : Port X × Port X :=
  (post z.1 z.2.1, post z.2.2.1 (c.xor z.2.1 z.2.2.2))

def wave (p : X × X) (z : Freq X) :=
  c.phase p.1 (c.xor z.1 z.2.1) * c.phase p.2 (c.xor z.2.2.1 z.2.2.2)

lemma stamp_injective : Function.Injective (stamp c) := by
  let undo (t : Port X × Port X) :=
    (t.1.1.1, t.1.2.1, t.2.1.1, c.xor t.1.2.1 t.2.2.1)
  have h : Function.LeftInverse undo (stamp c) :=
    fun z => by simp [stamp, post, undo]
  exact h.injective

variable [Fintype X] [Nonempty X]

def image : Matrix (X × X) (Port X × Port X) ℂ :=
  Matrix.of fun p => draw (stamp c) (wave c p)

lemma image_surj : Surj (image c) := by
  refine phase_sub_surj (c.prod c) (fun p => stamp c (p.1,dark c,p.2,dark c)) ?_
  intro x p
  rw [image, Matrix.of_apply, draw_at (stamp_injective c)]
  simp [wave]

abbrev cross (R a b u v : ℝ) : Tile (X × X) :=
  ⟨⟨(ground X R a u).prod (ground X R b v), image c, image_surj c⟩,
    pay X R a u + pay X R b v⟩

lemma read_cross (R a b u v : ℝ) (p : X × X) (g) :
    read ((cross c R a b u v).gen.mat p) g = ∑ z, wave c p z * g (stamp c z) :=
  read_draw ..

lemma cross_uniform (R a b u v : ℝ) : (cross c R a b u v).Uniform := by
  refine fixed_uniform (fun σ x i => draw_alg _ σ ?_ _)
  intro z
  rw [wave, map_mul, phase_alg, phase_alg]

variable {R a b u v : ℝ}

lemma cross_small (ha : |a| ≤ R) (hb : |b| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) :
    (cross c R a b u v).rad ≤ R :=
  small_prod (small_ground ha hu) (small_ground hb hv)

def plainPair (z : Freq X) := (post z.1 z.2.1, post z.2.2.1 z.2.2.2)

lemma read_pair_spare (R a b u v e f e' f' : ℝ) (p : X × X) (g) :
    read (((spare c R a u e f).prod (spare c R b v e' f')).gen.mat p) g =
      ∑ z, wave c p z * g (plainPair z) := by
  erw [read_prod, read_spare]
  conv_lhs =>
    arg 2; ext i; arg 2; ext j; rhs
    erw [read_spare]
  simp only [Finset.mul_sum, ← mul_assoc, Fintype.sum_prod_type, wave, plainPair]
  rfl



/-- Spare tap in first top row reaches second top endpoint. -/
def westMap (z : Port X × Port X) : Port X × Port X :=
  let k := z.1.2
  let l := z.2.2
  let t := c.xor k.2.2 l.1
  ((z.1.1,k.1,k.2.1,k.1), z.2.1,t,c.xor k.2.1 l.2.1,t)

lemma west_local (R a b u v : ℝ) :
    ((wiring X R a u a v).prod (ground X R b v)).net.Local
      ((ground X R a u).prod (ground X R b v)).net (westMap c) := by
  rintro _ _ _ ⟨⟨i,k,k',k''⟩,j,l,l',_⟩
  exact ⟨⟨i,k,k',k⟩,j, (fun h => congrArg₂ c.xor (k'' h) (l h)),
    (fun h => congrArg₂ c.xor (k' h) (l' h)),
    (fun h => congrArg₂ c.xor (k'' h) (l h))⟩

lemma print_west (R a b u v : ℝ) :
    Prints ((spare c R a u a v).prod (solo c R b v)) (cross c R a b u v) := by
  refine Prints.of _ rfl (west_local c R a b u v) ?_
  intro p g
  rw [read_cross, read_pair_spare]
  rfl

lemma print_tie (R a b u : ℝ) :
    Prints (cross c R a b u u) ((solo c R a u).prod (solo c R b u)) := by
  refine Prints.of _ rfl (west_local c R a b u u) ?_
  intro p g
  rw [read_cross, read_pair_spare]
  have e (z : Freq X) : westMap c (stamp c z) = plainPair z := by
    simp [stamp, plainPair, post, westMap]
  simp only [e]

def eastMap (z : Port X × Port X) : Port X × Port X :=
  let i := z.1.1
  let l := z.1.2
  let j := z.2.1
  let k := z.2.2
  let a := c.xor i.2.1 j.2.2
  let u := c.xor k.1 l.2.2
  (((c.xor i.1 j.1,a,a), (u,c.xor k.2.1 l.2.1,u)),
   ((j.1,j.2.1,j.2.1),(l.1,l.2.1,l.1)))

def turn (z : Freq X) : Freq X :=
  (c.xor z.1 z.2.2.1, c.xor z.2.2.2 z.2.1, z.2.2)

omit [Fintype X] [Nonempty X] in
lemma turn_involutive : Function.Involutive (turn c) :=
  fun z => by simp [turn]

omit [Fintype X] [Nonempty X] in
lemma east_stamp (z : Freq X) : eastMap c (plainPair z) = stamp c (turn c z) := by
  have cancel (k l : X) : c.xor (c.xor k l) k = l := by rw [c.xor_comm, c.xor_xor]
  simp [stamp, turn, eastMap, plainPair, post, cancel]

omit [Fintype X] [Nonempty X] in
lemma turn_wave (z : Freq X) (p : X × X) : wave c (c.shear p) z = wave c p (turn c z) := by
  obtain ⟨_,_⟩ := p
  simp [wave, turn]
  ring

lemma print_east (R a b u v : ℝ) :
    Prints (((spare c R a v a u).prod (spare c R b u a u)).rows c.shear)
      (cross c R a b u v) := by
  refine Prints.of (eastMap c) ?_ ?_ ?_
  · change pay X R a v + pay X R b u = pay X R a u + pay X R b v
    unfold pay; ring
  · rintro _ _ _ ⟨⟨⟨i,i',_⟩,l,l',l''⟩,⟨j,j',j''⟩,k,k',_⟩
    have a := fun h => congrArg₂ c.xor (i' h) (j'' h)
    have u := fun h => congrArg₂ c.xor (k h) (l'' h)
    exact ⟨⟨⟨(fun h => congrArg₂ c.xor (i h) (j h)),a,a⟩,
      u,(fun h => congrArg₂ c.xor (k' h) (l' h)),u⟩,⟨j,j',j'⟩,l,l',l⟩
  · intro p g
    rw [read_rows, read_pair_spare, read_cross]
    refine Fintype.sum_equiv (turn_involutive c).toPerm _ _ fun z => ?_
    exact congrArg₂ _ (turn_wave c z p) (congrArg g (east_stamp c z))

variable {w : Profile}

lemma cross_west (hw : w.Tight)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) (huv : u ≤ v) :
    Supply w R (Tile.west c a b u v) (cross c R a b u v) :=
  (Supply.prod hw (spare_top c hw ha hu ⟨huv,(abs_le.mp hv).2⟩) (solo_supply c hw hb hv)).more
    (print_west ..)

lemma cross_east (hw : w.Tight)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R)
    (hab : a ≤ b) (huv : v ≤ u) :
    Supply w R (Tile.east c a b u v) (cross c R a b u v) :=
  ((Supply.prod hw (spare_top c hw ha hv ⟨huv,(abs_le.mp hu).2⟩)
    (spare_bot c hw hb hu ⟨(abs_le.mp ha).1,hab⟩)).rows c.shear).more (print_east ..)

lemma cross_income_le (hw : w.Tight) (s : Side)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) (hab : a ≤ b) :
    income w s (cross c R a b u v) ≤ 0 := by
  rcases le_total u v with h|h
  · simpa [Tile.west, income_prod hw, signed_income c hw] using
      (cross_west c hw ha hb hu hv h).income_le hw s
  · simpa [Tile.east, income_rows hw, income_prod hw, signed_income c hw] using
      (cross_east c hw ha hb hu hv hab h).income_le hw s

def crossing (R : ℝ) (a b u v : Legs) : Patch (X × X) where
  port := Port X × Port X
  net := (groundLeg X R a u).prod (groundLeg X R b v)
  mat := image c
  surj := image_surj c
  pay := (pay X R a.1 u.1 + pay X R b.1 v.1, pay X R a.2 u.2 + pay X R b.2 v.2)

lemma crossing_tile (R : ℝ) (a b u v : Legs) (t : ℝ) :
    (crossing c R a b u v).tile t =
      cross c R (mix t a) (mix t b) (mix t u) (mix t v) := by
  simp only [Patch.tile, crossing]
  rw [Layout.map_prod, ground_map, ground_map,
    show mix t (pay X R a.1 u.1 + pay X R b.1 v.1, pay X R a.2 u.2 + pay X R b.2 v.2) =
      pay X R (mix t a) (mix t u) + pay X R (mix t b) (mix t v)
      from by simp only [pay, mix]; ring]
  rfl

lemma cross_income (hw : w.Tight) (hc : Score.Conic w) (s : Side)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) (hab : a ≤ b) :
    income w s (cross c R a b u v) = 0 := by
  refine le_antisymm (cross_income_le c hw s ha hb hu hv hab) ?_
  have mirror := cross_income_le c hw s ha hb hv hu hab
  have mid := income_mid hw hc s (crossing c R (a,a) (b,b) (u,v) (v,u))
  have eq : mix (1/2) (v,u) = mix (1/2) (u,v) := by rw [mix_mid, mix_mid]; simp [add_comm]
  simp only [crossing_tile, mix_fst, mix_snd, mix_diag, eq] at mid
  have bound : |mix (1/2) (u,v)| ≤ R := mix_bound ⟨by norm_num, by norm_num⟩ ⟨hu,hv⟩
  have tie := (print_tie c R a b (mix (1/2) (u,v))).income_le hw s
  rw [income_prod hw, solo_income c hw hc s ha bound, solo_income c hw hc s hb bound, add_zero] at tie

  linarith only [mirror,mid,tie]

lemma cross_covers (hw : w.Tight) (hc : Score.Conic w)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) (hab : a ≤ b) :
    (u ≤ v → Tile.Covers w R (cross c R a b u v) (Tile.west c a b u v)) ∧
      (v ≤ u → Tile.Covers w R (cross c R a b u v) (Tile.east c a b u v)) := by
  have cover {t} (h : Supply w R t (cross c R a b u v)) :=
    h.covers hw (fun s => cross_income c hw hc s ha hb hu hv hab)
      (cross_uniform c R a b u v) (cross_small c ha hb hu hv)
  exact ⟨fun h => cover (cross_west c hw ha hb hu hv h),
    fun h => cover (cross_east c hw ha hb hu hv hab h)⟩

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ
open Tensor.Flat PhaseCost

/-- Affine patch interface, including the two-chart crossing. -/
theorem paint {v : Profile} (hv : v.Tight) (hc : Score.Conic v) : RotationTree v := by
  constructor
  · intro X _ _ c R a b ha hb
    refine ⟨single c R a b, fun s hs => ?_⟩
    rw [single_tile]
    exact solo_covers c hv hc (mix_bound hs ha) (mix_bound hs hb)
  · intro X _ _ c R a b x y ha hb hx hy hab
    refine ⟨crossing c R a b x y, fun s hs => ?_⟩
    rw [crossing_tile]
    exact cross_covers c hv hc (mix_bound hs ha) (mix_bound hs hb)
      (mix_bound hs hx) (mix_bound hs hy) (mix_le hs hab)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.ColdLimit
section

/-!
# The cold model

This is an iterated ultrafilter: first take temperature to zero
at each fixed pace index. All phase-stable objects with a known
exact cold volume can be compared using switches.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open Tensor Tensor.Flat PeriodRelations.Score ShiftedLattice

variable {ι : Type} {v : Profile}

/-- Cold hypotheses and inner net. -/
structure ColdLimit (v : Profile) where
  snow : PeriodRelations.Score.ColdLimit v
  tight : v.Tight
  conic : Conic v
  paint : RotationTree v

namespace ColdLimit
variable (g : ColdLimit v) (s : Season ι)

def U : Ultrafilter (ι × g.snow.ι) :=
  s.U.bind fun i => g.snow.U.map (Prod.mk i)

lemma eventually_iff {p : ι × g.snow.ι → Prop} :
    (∀ᶠ j in g.U s, p j) ↔ ∀ᶠ i in s.U, ∀ᶠ k in g.snow.U, p (i,k) := .rfl

lemma tendsto_fst : Tendsto (Prod.fst : ι × g.snow.ι → ι) (g.U s) s.U :=
  fun _ h => (g.eventually_iff s).mpr (Eventually.mono h fun _ hi => .of_forall fun _ => hi)

/-- Patch exceptionally hot inner indices. -/
lemma fits (i : ι) : ∃ k, g.snow.t k ≤ s.eps i :=
  (g.snow.zero.eventually (ge_mem_nhds (s.eps_pos i))).exists

def atIndex (i : ι) (k : g.snow.ι) : g.snow.ι :=
  if g.snow.t k ≤ s.eps i then k else (g.fits s i).choose

lemma eventually_at (i : ι) : ∀ᶠ k in g.snow.U, g.atIndex s i k = k :=
  (g.snow.zero.eventually (ge_mem_nhds (s.eps_pos i))).mono fun _ h => ite_eq_left h

lemma tends_at (i : ι) : Tendsto (g.atIndex s i) g.snow.U g.snow.U :=
  tendsto_id.congr' ((g.eventually_at s i).mono fun _ h => h.symm)

def model : Model s where
  κ := ι × g.snow.ι
  W := {
    U := g.U s
    eps j := s.eps j.1
    eps_pos _ := s.eps_pos _
    eps_zero := s.eps_zero.comp (g.tendsto_fst s)
    side j := s.side j.1
    t j := g.snow.t (g.atIndex s j.1 j.2)
    price _ := g.snow.price _
    t_le j := by
      unfold atIndex
      split
      · assumption
      · exact (g.fits s j.1).choose_spec }
  ix := Prod.fst
  eps _ := rfl
  side _ := rfl
  follows := g.tendsto_fst s

lemma trim_inner {f : ι × g.snow.ι → ℝ} {r : ι → ℝ}
    (h : ∀ i, Tendsto (fun k => f (i,k)) g.snow.U (𝓝 (r i))) :
    trim (g.U s) f = trim (g.U s) (fun j => r j.1) := by
  rw [← sub_eq_zero, ← trim_sub, ← map_zero (algebraMap ℝ (RealGerm (g.U s))), trim_tendsto_iff]
  intro a ha
  refine (g.eventually_iff s).mpr (.of_forall fun i => ?_)
  exact (show Tendsto (fun k => f (i,k) - r i) _ (𝓝 0) from
    (sub_self (r i)) ▸ (h i).sub_const _).eventually ha

lemma tends_trim {f : ι → ℝ} {r : ℝ} :
    trim (g.U s) (fun j => f j.1) = liftH r ↔ Tendsto f s.U (𝓝 r) := by
  change trim _ _ = algebraMap ℝ (RealGerm (g.U s)) r ↔ _
  rw [trim_tendsto_iff]
  refine ⟨fun h a ha => ?_, fun h => h.comp (g.tendsto_fst s)⟩
  have h' : ∀ᶠ j : ι × g.snow.ι in g.U s, f j.1 ∈ a := h.eventually ha
  exact ((g.eventually_iff s).mp h').mono fun _ hi => hi.exists.choose_spec

end ColdLimit

variable {s : Season ι} {X : ThermalReg s.thermalScale}
variable (g : ColdLimit v)

lemma Tile.Uniform.firm {X : Type} {p : Tile X} (hp : p.Uniform) : p.gen.Firm := by
  intro σ
  obtain ⟨z,hz,he⟩ := hp σ
  exact ⟨fun _ => z, Layout.pure_const _ _, fun _ => hz, he⟩

lemma Tile.Balanced.volume {X : Type} [Fintype X] [Nonempty X] {p : Tile X}
    (h : p.Balanced v) (hp : p.Uniform) (side : Side) :
    Tendsto (fun k => p.gen.vol ⟨_, g.snow.price k, side⟩ + p.pay) g.snow.U (𝓝 0) := by
  have ht := p.gen.tendsto_coldVolume g.tight (.zero _) side
  simp_rw [Pi.zero_apply, fee_const _ _ p.gen.vec_ne, add_zero] at ht
  rw [← tendsto_nhds_unique (ht.add_const _) (h side)]
  simpa only [Gen.thaw_zero] using (g.snow.vol p.gen hp.firm (.zero _) side).add_const p.pay

variable [Sound]

/-- Switch-stable with cold volume zero. -/
structure UniformZeroVolume (p : Series s X) : Prop where
  uniform (i) : (p.tile i).Uniform
  zero : vol (p.lat (g.model s)) = 0

lemma uniform_zeroVolume_of_balanced (p : Series s X) (h : ∀ i, (p.tile i).Balanced v)
    (hp : ∀ i, (p.tile i).Uniform) : UniformZeroVolume g p := by
  refine ⟨hp, ?_⟩
  rw [Series.vol_lat]
  refine (g.trim_inner s (r := fun _ => 0) (fun i => ?_)).trans ?_
  · exact ((h i).volume g (hp i) (s.side i)).comp (g.tends_at s i)
  · simp
    rfl

lemma uniform_zeroVolume_of_gem (p : Series s X) (h : ∀ i, (p.tile i).Gem) : UniformZeroVolume g p :=
  ⟨fun i => (h i).uniform, p.vol_zero _ h⟩

lemma Figure.uniform_zeroVolume (p : Figure s X) : UniformZeroVolume g p.toSeries :=
  uniform_zeroVolume_of_gem g _ p.gem

lemma Board.call_ice {p q : Series s X} (d : Board p q)
    (hp : UniformZeroVolume g p) (hq : UniformZeroVolume g q) (r : ℝ) :
    call (p.lat (g.model s)) (q.lat (g.model s)) r =
      trim (g.U s) (fun j => d.ice v r j.1) := by
  rw [d.call_fee _ r hp.zero]
  refine g.trim_inner s (fun i => ?_)
  exact ((d.bin i).snow_heat _ _ r g.snow (hp.uniform i) (hq.uniform i) (s.side i)).comp (g.tends_at s i)

lemma ColdLimit.cold_calls (hc : (g.model s).OK) (p q : Figure s X)
    (d : Panel p q) (r : ℝ) :
    Tendsto (d.ice v r) s.U (𝓝 (call (p.pt (g.model s)) (q.pt (g.model s)) r)) := by
  rw [← g.tends_trim s]
  exact (p.lift_call (g.model s) hc q r |>.trans
    (d.call_ice g (p.uniform_zeroVolume g) (q.uniform_zeroVolume g) _)).symm

namespace ColdLimit
variable (hc : (g.model s).OK) (a : Batch s v)
include hc

lemma warm_le (p q : Figure s X) (r : ℝ) :
    call (p.lat (s.warm a)) (q.lat (s.warm a)) r ≤
    liftH (call (p.pt (g.model s)) (q.pt (g.model s)) r) := by
  let d : Panel p q := .box ..
  have hu := (g.cold_calls hc p q d r).add (s.eps_zero.mul_const (Real.log 2))
  rw [zero_mul, add_zero] at hu
  rw [d.call_fee (s.warm a) r (p.vol_lat _)]
  exact (trim_mono (.of_forall fun i =>
    show d.heat r i (a i) ≤ d.ice v r i + s.eps i * Real.log 2 from
      (d.bin i).heat_le _ _ _ g.tight (p.gem i) (q.gem i) (a i) (s.side i))).trans
    (trim_tendsto_iff.mpr hu).le

lemma warm_thin (p q : Figure s X) :
    Thin (p.lat (s.warm a)) (q.lat (s.warm a)) :=
  ⟨_, integrable_call .., fun r _ => g.warm_le hc a p q r⟩

lemma warm_ok [Frames] : (s.warm a).OK where
  signed hX c x y := by
    rw [← Series.lat_wire_zero]
    let p := Figure.wire hX 0
    let q := Figure.signed hX c x y
    exact ⟨g.warm_thin hc a p q, g.warm_thin hc a q p⟩

def twin [Frames] [HasCellAction] [HasInterchange] (hc : (g.model s).OK)
    (hr : Ridge (g.model s)) : Twin v s where
  cold := g.model s
  basic_cold := hc.basic _
  ridge := hr
  basic_warm a := (g.warm_ok hc a).basic _
  contract_call a _ p q r :=
    (HeightGroup.strictMono_liftH.le_iff_le).mp <|
      (p.lift_call (s.warm a) (g.warm_ok hc a) q r).le.trans (g.warm_le hc a p q r)
  cold_calls := g.cold_calls hc
  warm_calls a := Figure.tends_fee _ (g.warm_ok hc a)

end ColdLimit

/-! ### Exact action of finite covers -/

open scoped Matrix.Norms.L2Operator

lemma uniform_zeroVolume_le_of_made (p q : Series s X)
    (h : ∀ i, (p.tile i).Made (q.tile i)) :
    p.lat (g.model s) ≤ q.lat (g.model s) := by
  classical
  let W := (g.model s).W
  change p.lat _ ≤ q.lat _
  refine p.lat_le_of_routes _ (c := W.eps) ?_ ((g.eventually_iff s).mpr ?_)
  · change W.Mild (fun j => W.eps j / W.eps j)
    simpa [div_self (W.eps_pos _).ne'] using W.mild_const 1
  refine .of_forall fun i => ?_
  obtain ⟨hp,E,hE,hm⟩ := h i
  have ht : Tendsto (fun k => W.t (i,k)) g.snow.U (𝓝 0) :=
    g.snow.zero.comp (g.tends_at s i)
  have he := ht.const_mul ‖E‖
  rw [mul_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds (s.eps_pos i))] with k hk
  have hn := (s.eps_pos i).le
  exact Tile.play_routes hp ⟨E, ⟨hn, hE.mono hn, (ThermalPrice.op_iff ..).mpr <|
    le_trans ((le_div_iff₀ (W.t_pos _)).mpr hk)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))⟩, hm⟩

section
variable [HasInterchange]

/-- A family of masks presents the target lattice point, provided
that they cover a GEM representative. -/
lemma frosted_of_cover (q : Series s X) (hq : ∀ i, (q.tile i).Gem)
    (f : ∀ i, Tile (X i)) (R : ℝ)
    (h : ∀ i, Tile.Covers v (R * s.eps i) (f i) (q.tile i)) :
    ∃ p : Series s X, p.tile = f ∧ UniformZeroVolume g p ∧ p.lat (g.model s) = q.lat (g.model s) := by
  let p : Series s X := ⟨f, (s.mild_const R).of_le fun i =>
    (div_le_iff₀ (s.eps_pos i)).mpr (h i).rad⟩
  have hp := uniform_zeroVolume_of_balanced g p (fun i => (h i).tight) (fun i => (h i).uniform)
  refine ⟨p, rfl, hp, ?_⟩
  choose u hu using fun i => (h i).made
  let t : Series s unitR := ⟨u, (s.mild_const R).of_le fun i =>
    (div_le_iff₀ (s.eps_pos i)).mpr (hu i).2.2.1⟩
  have ht := uniform_zeroVolume_of_balanced g t (fun i => (hu i).1) (fun i => (hu i).2.1)
  have htu : t.lat (g.model s) = (Series.wire unitR 0).lat (g.model s) := by
    rw [Series.lat_wire_zero]
    exact t.lat_scalar _ ht.zero

  apply eq_of_le_of_vol _ (by rw [hp.zero, q.vol_zero _ hq])
  have e := Series.relabel_lat_congr (g.model s)
    (Series.prod_lat_congr (p := q) rfl htu) (Y := X) (fun _ => .prodPUnit ..)
  rw [Series.lat_unit_right] at e
  rw [← e]
  exact uniform_zeroVolume_le_of_made g _ _ (fun i => (hu i).2.2.2)

end

/-! ### Patches as a convexity certificate -/

open scoped unitInterval

namespace ColdLimit

abbrev Pad (X : ThermalReg s.thermalScale) := Floor (g.model s).W ((g.model s).post X)

/-- A lattice point represented by a finite-level family. -/
def Frozen (f : ∀ i, Tile (X i)) (x : g.Pad X) : Prop :=
  ∃ p : Series s X, p.tile = f ∧ UniformZeroVolume g p ∧ p.lat (g.model s) = x

def Painted (t : I) (x y z : g.Pad X) : Prop :=
  ∃ F : ∀ i, Patch (X i),
    g.Frozen (fun i => (F i).tile 0) x ∧
    g.Frozen (fun i => (F i).tile 1) y ∧
    g.Frozen (fun i => (F i).tile t) z

theorem paint_uniq {f : ∀ i, Tile (X i)} {x y : g.Pad X}
    (h : g.Frozen f x) (k : g.Frozen f y) : x = y := by
  obtain ⟨p,rfl,_,rfl⟩ := h
  obtain ⟨q,e,_,rfl⟩ := k
  rw [Series.ext' (fun i => congrFun e i)]

lemma frozen_call {f h : ∀ i, Tile (X i)} {x y : g.Pad X}
    (hx : g.Frozen f x) (hy : g.Frozen h y) (r : ℝ) :
    call x y r =
      trim (g.U s) (fun j => (f j.1).ice (h j.1) 0 r v (s.side j.1)) := by
  obtain ⟨p,rfl,hp,rfl⟩ := hx
  obtain ⟨q,rfl,hq,rfl⟩ := hy
  exact (Board.box p q).call_ice g hp hq r

theorem convex_call {t : I} {x y z x' y' z' : g.Pad X}
    (h : g.Painted t x y z) (h' : g.Painted t x' y' z') (r s' : ℝ) :
    call z z' (ray r s' t) ≤
      algebraMap ℝ _ (1 - (t:ℝ)) * call x x' r +
      algebraMap ℝ _ (t:ℝ) * call y y' s' := by
  obtain ⟨F, fx, fy, fz⟩ := h
  obtain ⟨F', fx', fy', fz'⟩ := h'
  erw [g.frozen_call fz fz', g.frozen_call fx fx', g.frozen_call fy fy',
    ← trim_const_mul, ← trim_const_mul, ← trim_add]
  refine trim_mono (.of_forall fun j => ?_)
  simpa only [ray, mix, mul_zero, zero_add, sub_zero, sub_self, one_mul, zero_mul, add_zero]
    using (F j.1).ice_tile (F' j.1) (0,0) (r,s') g.tight g.conic (s.side j.1) t.property

omit [Sound] in
lemma const_patch {T : Type} (x : Tile T) : ∃ p : Patch T, ∀ r, p.tile r = x := by
  obtain ⟨⟨⟨port,net⟩,mat,hs⟩,a⟩ := x
  let f : ℝ → Legs := fun r => (r,r)
  refine ⟨⟨port,net.map f,mat,hs,f a⟩, fun r => ?_⟩
  have hm (y) : mix r (f y) = y := by unfold mix f; dsimp; ring
  have hi : mix r ∘ f = id := funext hm
  simp only [Patch.tile, hm]
  congr 3
  rw [← Layout.map_comp, hi, Layout.map_id]

lemma painted_const {f : ∀ i, Tile (X i)} {x : g.Pad X}
    (h : g.Frozen f x) (t : I) : g.Painted t x x x := by
  choose F hf using fun i => const_patch (f i)
  refine ⟨F, ?_⟩
  simpa only [hf] using And.intro h (And.intro h h)

lemma Painted.left {t : I} {x y z : g.Pad X}
    (h : g.Painted t x y z) : g.Painted t x x x :=
  g.painted_const h.choose_spec.1 _

lemma Painted.right {t : I} {x y z : g.Pad X}
    (h : g.Painted t x y z) : g.Painted t y y y :=
  g.painted_const h.choose_spec.2.1 _

end ColdLimit
end GHZ
end OAI.NumberTheory.Transcendence.Schanuel
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.AffineSegments
section

/-!
# Mask segments are chords
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open Tensor.Flat Tensor ShiftedLattice
open scoped unitInterval

namespace ColdLimit
variable {ι : Type} {v : Profile} {s : Season ι}
variable {X : ThermalReg s.thermalScale} [Sound] {g : ColdLimit v}

def Clock {U : Ultrafilter ι} (t : I) (f g : ℝ → RealGerm U) : Prop :=
  ∀ r, f (t * r) ≤ algebraMap ℝ _ (t:ℝ) * g r

theorem Painted.left_clock {t : I} {x y z : g.Pad X}
    (h : g.Painted t x y z) :
    Clock t (call x z) (call x y) ∧ Clock t (call z x) (call y x) := by
  constructor <;> intro r
  · simpa only [ray, mul_zero, zero_add, call_zero, gap_self] using g.convex_call (h.left g) h 0 r
  · simpa only [ray, mul_zero, zero_add, call_zero, gap_self] using g.convex_call h (h.left g) 0 r

theorem Painted.right_clock {t : I} {x y z : g.Pad X}
    (h : g.Painted t x y z) :
    Clock (σ t) (call y z) (call y x) ∧ Clock (σ t) (call z y) (call x y) := by
  constructor <;> intro r
  · simpa only [ray, mul_zero, add_zero, call_zero, gap_self, unitInterval.coe_symm_eq]
      using g.convex_call (h.right g) h r 0
  · simpa only [ray, mul_zero, add_zero, call_zero, gap_self, unitInterval.coe_symm_eq]
      using g.convex_call h (h.right g) r 0

lemma Clock.thin {t : I} {x y x' y' : g.Pad X}
    (h : Clock t (call x' y') (call x y)) (k : Thin x y) :
    Thin x' y' := by
  obtain ⟨f, hf, hk⟩ := k
  refine ⟨f, hf, fun r hr => (call_anti x' y' (mul_le_of_le_one_left hr t.2.2)).trans
    ((h r).trans ((mul_le_of_le_one_left (call_nonneg x y r) ?_).trans (hk r hr)))⟩
  rw [← map_one (algebraMap ℝ _)]
  exact HeightGroup.strictMono_liftH.monotone t.2.2

theorem Painted.same {t : I} {x y z : g.Pad X}
    (h : g.Painted t x y z) (k : Same x y) : Same x z :=
  ⟨h.left_clock.1.thin k.1, h.left_clock.2.thin k.2⟩

abbrev Room (g : ColdLimit v) (X : ThermalReg s.thermalScale) :=
  Presentation.Space (g.model s).W ((g.model s).post X)

lemma Clock.lower {t : I} {x y x' y' : g.Room X}
    (h : Clock t (call x'.val y'.val) (call x.val y.val)) (r : ℝ) :
    call x' y' (t * r) ≤ t * call x y r := by
  apply (HeightGroup.strictMono_liftH (H := RealGerm (g.model s).W.U)).le_iff_le.mp
  rw [Component.liftH_call]
  change _ ≤ algebraMap ℝ _ _
  rw [map_mul, show algebraMap ℝ _ (call x y r) = _ from Component.liftH_call x y r]
  exact h r

lemma dist_clock {t : I} {x y z : g.Room X}
    (h : Clock t (call x.val z.val) (call x.val y.val) ∧
      Clock t (call z.val x.val) (call y.val x.val)) :
    dist z x ≤ t * dist x y := by
  by_cases ht : (t:ℝ) = 0
  · have h₁ := h.1.lower 0
    have h₂ := h.2.lower 0
    rw [ht, zero_mul, zero_mul, call_zero] at h₁ h₂
    have he : z = x := le_antisymm (gap_eq_zero.mp (h₁.antisymm (gap_nonneg ..)))
      (gap_eq_zero.mp (h₂.antisymm (gap_nonneg ..)))
    simp [he, ht]
  rw [← CAT.dist_chord_left]
  apply dist_le_of_call <;> intro r <;> rw [← mul_div_cancel₀ r ht]
  · rw [call_from_chord]
    exact h.2.lower _
  · rw [call_to_chord]
    exact h.1.lower _

theorem chord_painted {t : I} {x y z : g.Room X}
    (h : g.Painted t x.val y.val z.val) : CAT.chord x y t = z := by
  symm
  apply CAT.eq_chord (dist_clock h.left_clock)
  rw [dist_comm x y]
  exact dist_clock h.right_clock

/-! ## Applying paint -/

open Figure

def legs (e x y : ℝ) : Legs := (x*e,y*e)

omit [Sound] in
lemma mix_legs (e x y : ℝ) (t : I) :
    mix t (legs e x y) = ray x y t * e := by
  simp only [mix, legs, ray]; ring

omit [Sound] in
lemma legs_bound (e : ℝ) (he : 0 ≤ e) (x y : ℝ) {R : ℝ}
    (h : max |x| |y| ≤ R) : BoundedLegs (R*e) (legs e x y) := by
  simpa only [BoundedLegs, legs, abs_mul, abs_of_nonneg he,
    ← max_le_iff, ← max_mul_of_nonneg _ _ he]
    using mul_le_mul_of_nonneg_right h he

abbrev pane (g : ColdLimit v) (p : Figure s X) : g.Pad X := p.lat (g.model s)

lemma painted_path (f : I → g.Pad X) (F : ∀ i, Patch (X i))
    (h : ∀ t : I, g.Frozen (fun i => (F i).tile (t:ℝ)) (f t))
    (t : I) : g.Painted t (f 0) (f 1) (f t) :=
  ⟨F, h 0, h 1, h t⟩

variable [HasInterchange]
variable (g)

lemma frozen_pane (p : Figure s X) (f : ∀ i, Tile (X i)) (R : ℝ)
    (h : ∀ i, Tile.Covers v (R * s.eps i) (f i) (p.tile i)) :
    g.Frozen f (g.pane p) :=
  frosted_of_cover g _ p.gem f R h

variable [Frames] (hX : X.Warm) (c : ∀ i, Config (X i))

lemma painted_signed (a b a' b' : ℝ) (t : I) :
    g.Painted t
      (g.pane (signed hX c a b)) (g.pane (signed hX c a' b'))
      (g.pane (signed hX c (ray a a' t) (ray b b' t))) := by
  let R := max (max |a| |a'|) (max |b| |b'|)
  choose F hF using fun i =>
    g.paint.signed (R := R * s.eps i) (c i)
      (legs_bound _ (s.eps_pos i).le a a' (le_max_left ..))
      (legs_bound _ (s.eps_pos i).le b b' (le_max_right ..))
  have h : ∀ t : I, g.Frozen (fun i => (F i).tile t)
      (g.pane (signed hX c (ray a a' t) (ray b b' t))) := by
    intro t
    refine g.frozen_pane _ _ R (fun i => ?_)
    have he := hF i t t.property
    rw [mix_legs, mix_legs] at he
    exact he
  simpa [ray] using painted_path (fun t => g.pane (signed hX c (ray a a' t) (ray b b' t))) F h t

def Color (f : ∀ i, Tile (((GateSystem.pair X X)) i)) (a b u w : ℝ) : Prop :=
  (u ≤ w → g.Frozen f (g.pane (west hX c a b u w))) ∧
  (w ≤ u → g.Frozen f (g.pane (east hX c a b u w)))

lemma color_chart {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b')
    (u w u' w' : ℝ) :
    ∃ F : ∀ i, Patch (((GateSystem.pair X X)) i), ∀ t : I, g.Color hX c (fun i => (F i).tile t)
      (ray a a' t) (ray b b' t) (ray u u' t) (ray w w' t) := by
  let R := max (max (max |a| |a'|) (max |b| |b'|)) (max (max |u| |u'|) (max |w| |w'|))
  choose F hF using fun i =>
    g.paint.across (R := R * s.eps i) (c i)
      (legs_bound _ (s.eps_pos i).le a a' (le_max_of_le_left (le_max_left ..)))
      (legs_bound _ (s.eps_pos i).le b b' (le_max_of_le_left (le_max_right ..)))
      (legs_bound _ (s.eps_pos i).le u u' (le_max_of_le_right (le_max_left ..)))
      (legs_bound _ (s.eps_pos i).le w w' (le_max_of_le_right (le_max_right ..)))
      ⟨mul_le_mul_of_nonneg_right h (s.eps_pos i).le,
        mul_le_mul_of_nonneg_right h' (s.eps_pos i).le⟩
  refine ⟨F, fun t => ⟨fun h => g.frozen_pane _ _ R (fun i => ?_),
    fun h => g.frozen_pane _ _ R (fun i => ?_)⟩⟩
  all_goals
    have he := hF i t t.property
    rw [mix_legs, mix_legs, mix_legs, mix_legs] at he
  · exact he.1 (mul_le_mul_of_nonneg_right h (s.eps_pos i).le)
  · exact he.2 (mul_le_mul_of_nonneg_right h (s.eps_pos i).le)

lemma painted_chart {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b')
    (u w u' w' : ℝ) (t : I) :
    g.Painted t
      (g.pane (chart hX c a b u w)) (g.pane (chart hX c a' b' u' w'))
      (g.pane (chart hX c (ray a a' t) (ray b b' t) (ray u u' t) (ray w w' t))) := by
  obtain ⟨F,hF⟩ := g.color_chart hX c h h' u w u' w'
  let f (t : I) := g.pane (chart hX c (ray a a' t) (ray b b' t) (ray u u' t) (ray w w' t))
  have hf (t : I) : g.Frozen (fun i => (F i).tile t) (f t) := by
    unfold f chart
    split
    · next h => exact (hF t).1 h
    · next h => exact (hF t).2 (not_le.mp h).le
  simpa [f, ray] using painted_path f F hf t

lemma chart_tie {a b : ℝ} (h : a ≤ b) (u : ℝ) :
    g.pane (west hX c a b u u) = g.pane (east hX c a b u u) := by
  obtain ⟨F,hF⟩ := g.color_chart hX c h h u u u u
  have he := hF 0
  simp [ray] at he
  exact g.paint_uniq (he.1 le_rfl) (he.2 le_rfl)

lemma straight (hc : (g.model s).OK) : Straight (g.model s) where
  tie hX c _ _ h u := pt_eq _ hc (g.chart_tie hX c h u)
  chord_signed hX c a b a' b' p := by
    apply chord_painted (g := g)
    rw [val_pt _ _ hc, val_pt _ _ hc, val_pt _ _ hc]
    exact g.painted_signed ..
  chord_chart hX c _ _ _ _ h h' u w u' w' p := by
    apply chord_painted (g := g)
    rw [val_pt _ _ hc, val_pt _ _ hc, val_pt _ _ hc]
    exact g.painted_chart hX c h h' u w u' w' p

/-! ## Qualifying by painting -/

variable [HasCellAction]

abbrev InRoom (p : Figure s X) : Prop :=
  Same (origin _ _) (g.pane p)

/-- Qualification from wires. -/
def InWires (s : Season ι) (g : ColdLimit v) : Prop :=
  ∀ {X : ThermalReg s.thermalScale} (hX : X.Warm) (a : ℝ), g.InRoom (Figure.wire hX a)

variable (hw : InWires s g)
include hw

omit [HasCellAction] [HasInterchange] in
lemma in_diag (a : ℝ) : g.InRoom (signed hX c a a) := by
  change Same _ ((Series.signed c a a).lat _)
  rw [Series.lat_diag]
  exact hw hX a

lemma in_west {a b u : ℝ} (h : a < b) (hu : u = (a+b)/2) :
    g.InRoom (west hX c a b u u) := by
  let t : I := ⟨1/2, by constructor <;> norm_num⟩
  have hp := g.painted_chart hX c h.le h.le a b b a t
  have hd (x) : ray x x t = x := by unfold ray; ring
  have hm : ray a b t = u := by rw [hu]; unfold ray t; dsimp; ring
  have hn : ray b a t = u := by rw [hu]; unfold ray t; dsimp; ring
  rw [hd, hd, hm, hn, chart, ite_eq_left h.le, chart, ite_eq_right h.not_ge, chart, ite_eq_left le_rfl] at hp
  have h₀ : g.InRoom (west hX c a b a b) :=
    Series.same_prod (g.in_diag hX c hw a) (g.in_diag hX c hw b)
  have h₁ : g.InRoom (east hX c a b b a) := by
    change Same _ ((Series.relabel (west hX c a b a b).toSeries
      (Y := (GateSystem.pair X X)) (fun i => (c i).shear)).lat _)
    rw [Series.lat_relabel]
    exact same_gate h₀ _
  exact h₀.trans (hp.same (h₀.symm.trans h₁))

lemma in_signed_pair {a u : ℝ} (h : a < u) :
    g.InRoom (signed hX c a u) ∧ g.InRoom (signed hX c u a) := by
  let b := 2*u-a
  let p := signed hX c a u
  let q := signed hX c b u
  have hw₀ : g.InRoom (p.prod q) := g.in_west hX c hw (by dsimp [b]; linarith) (by dsimp [b]; ring)
  have hw₁ : g.InRoom ((p.wing c).prod q) := by
    change Same _ (((p.toSeries.wing c).prod q.toSeries).lat _)
    rw [Series.lat_wing_prod]
    exact same_gate hw₀ _
  have hs := (Series.same_prod_right (g.model s) p.toSeries (p.toSeries.wing c) q.toSeries).mp
    (hw₀.symm.trans hw₁)
  change Same (g.pane p) (((Series.signed c a u).wing c).lat _) at hs
  rw [Series.lat_wing_signed] at hs
  let t : I := ⟨1/2, by constructor <;> norm_num⟩
  have hs' := (g.painted_signed hX c a u u a t).same hs
  rw [show ray u a t = ray a u t by unfold ray t; dsimp; ring] at hs'
  have hk := (g.in_diag hX c hw _).trans hs'.symm
  exact ⟨hk, hk.trans hs⟩

theorem ok : (g.model s).OK where
  signed hX c a b := by
    rcases lt_trichotomy a b with h|rfl|h
    · exact (g.in_signed_pair hX c hw h).1
    · exact g.in_diag hX c hw a
    · exact (g.in_signed_pair hX c hw h).2

end ColdLimit
end GHZ
end OAI.NumberTheory.Transcendence.Schanuel
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Gauge
section

/-!
# Closing the gauge

The cold qualification and geometry input on wires comes from
the ExteriorCost law. We identify the prices by an option-packed bin.
We collect the cold and warm statements into GaugeExistence.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open ExteriorCost ShiftedLattice PeriodRelations.Score Tensor Tensor.Flat

namespace OBin

section
variable (X : Type) [Fintype X] [Nonempty X] (a b : ℝ)

abbrev bin :
    Bin (Tile.wire X a).gen.portLayout (Tile.wire X b).gen.portLayout where
  dst := (PortLayout.atom a (Option X)).prod (.atom b (Option X))
  inL x := (some x, none)
  inR x := (none, some x)
  injL _ _ h := Option.some.inj (congrArg Prod.fst h)
  injR _ _ h := Option.some.inj (congrArg Prod.snd h)
  localL _ _ _ h := ⟨fun k => congrArg some (h k), fun _ => rfl⟩
  localR _ _ _ h := ⟨fun _ => rfl, fun k => congrArg some (h k)⟩
  y := b
  tag i := i.2.isSome
  tagAt _ _ h := congrArg Option.isSome (h.2 rfl)
  tagL _ := rfl
  tagR _ := rfl

lemma rad : (bin X a b).dst.rad ≤ max |a| |b| :=
  (PortLayout.rad_prod_le ..).trans (max_le_max (PortLayout.rad_atom_le ..) (PortLayout.rad_atom_le ..))

lemma gen :
    ThermalPrice.vec ((bin X a b).gen (Tile.wire X a) (Tile.wire X b)).mat = switchTensor X := by
  classical
  funext ⟨x, i⟩
  let d := bin X a b
  change ((Tile.wire X a).gen.mat * probe d.inL + (Tile.wire X b).gen.mat * probe d.inR) x i = _
  erw [Gen.wire_mat, Matrix.one_mul, Matrix.one_mul, Matrix.add_apply,
    probe_apply, probe_apply, switchTensor]
  dsimp [d, bin]
  change Option X × Option X at i
  split
  · next hi =>
      have hn : ¬(none,some x) = i := fun h => by cases h.trans hi.symm
      erw [ite_eq_right hn, ite_eq_left (Or.inl hi.symm), add_zero]
  · next hi =>
      split
      · next hj => erw [ite_eq_left (Or.inr hj.symm), zero_add]
      · next hj => rw [ite_eq_right (fun h => h.elim (fun e => hi e.symm) (fun e => hj e.symm)), zero_add]

lemma layout (side : Side) (h : ℝ) :
    ((bin X a b).gen (Tile.wire X a) (Tile.wire X b)).portLayout.scene (side.hub h) X =
    switchLayout X side h a b := by
  change (Layout.atom _ _).prod (((PortLayout.atom a _).prod (.atom b _)).bank) = _
  rw [PortLayout.prod_bank, PortLayout.atom_bank, PortLayout.atom_bank]
  rfl

lemma score (r : ℝ) :
    (fun z => (bin X a b).score (Tile.wire X a) (Tile.wire X b) r z.2) =
    @switchScore X r := by
  funext z
  change (bif z.2.2.isSome then 0 + -r else 0) = _
  simp [switchScore]

theorem tower {v : Profile} (hv : v.Tight) (side : Side) (r : ℝ) :
    Tendsto (fun h => switchCost v X side h a b r - h * Real.log (Fintype.card X))
      atTop (𝓝 ((bin X a b).ice (Tile.wire X a) (Tile.wire X b) r v side)) := by
  refine (Gen.tendsto_coldVolume _ hv ((bin X a b).isScore _ _ r) side).congr (fun h => ?_)
  rw [switchCost, layout, gen, ← score X a b]


end

end OBin

variable {ι : Type}

lemma tendsto_outer {f : ι × ℝ → ℝ} {l : Filter ι} {z : ℝ} {g : ι → ℝ}
    (h : Tendsto f (l.curry atTop) (𝓝 z))
    (hg : ∀ i, Tendsto (fun t => f (i,t)) atTop (𝓝 (g i))) :
    Tendsto g l (𝓝 z) := by
  intro s hs
  obtain ⟨t, ht, hc, hts⟩ := exists_mem_nhds_isClosed_subset hs
  have he : ∀ᶠ i in l, ∀ᶠ x in atTop, f (i,x) ∈ t := h.eventually ht
  exact he.mono fun i hi => hts (hc.mem_of_tendsto (hg i) hi)

namespace ColdLimit
variable {v : Profile} {s : Season ι}

def optionBoard (X : ThermalReg s.thermalScale) (a b : ℝ) :
    Board (Series.wire X a) (Series.wire X b) where
  bin i := OBin.bin (X i) (a * s.eps i) (b * s.eps i)
  rad := by
    refine (s.mild_const (max |a| |b|)).of_le (fun i => (div_le_iff₀ (s.eps_pos i)).mpr ?_)
    exact (OBin.rad ..).trans (by
      rw [abs_mul, abs_mul, abs_of_pos (s.eps_pos i), max_mul_of_nonneg _ _ (s.eps_pos i).le])

variable {X : ThermalReg s.thermalScale}
variable (g : ColdLimit v) (h : SwitchLimit)
include h

include g in
lemma option_lim (hX : X.Warm) (a b r : ℝ) :
    Tendsto ((optionBoard X a b).ice v r) s.U
      (𝓝 (gaussianCall ((b - a)*Real.sqrt X.rate) r)) := by
  apply tendsto_outer (f := fun p => switchCost v (X p.1) (s.side p.1) p.2
    (s.eps p.1 * a) (s.eps p.1 * b) r - p.2 * Real.log (Fintype.card (X p.1)))
  · have he := h (v := fun _ => v) (fun _ => g.tight) (fun _ => g.conic) X Side.east r
      (.of_forall s.eps_pos) s.eps_zero hX.hasRate
      (tendsto_const_nhds (x := a)) (tendsto_const_nhds (x := b))
    have hw := h (v := fun _ => v) (fun _ => g.tight) (fun _ => g.conic) X Side.west r
      (.of_forall s.eps_pos) s.eps_zero hX.hasRate
      (tendsto_const_nhds (x := a)) (tendsto_const_nhds (x := b))
    intro t ht
    refine ((he.eventually ht).and (hw.eventually ht)).mono (fun p k => ?_)
    dsimp
    cases s.side p.1
    · exact k.1
    · exact k.2
  · intro i
    dsimp
    rw [mul_comm _ a, mul_comm _ b]
    exact OBin.tower (X i) _ _ g.tight _ _

variable [Sound] [Frames]

lemma call_wire (hX : X.Warm) (a b r : ℝ) :
    call (g.pane (Figure.wire hX a)) (g.pane (Figure.wire hX b)) r =
      liftH (gaussianCall ((b - a)*Real.sqrt X.rate) r) :=
  ((optionBoard X a b).call_ice g
    ((Figure.wire hX a).uniform_zeroVolume g) ((Figure.wire hX b).uniform_zeroVolume g) r).trans
    ((g.tends_trim s).mpr (g.option_lim h hX a b r))

lemma thin_wire (hX : X.Warm) (a b : ℝ) :
    Thin (g.pane (Figure.wire hX a)) (g.pane (Figure.wire hX b)) :=
  ⟨_, integrableOn_gaussianCall _, fun _ _ => (g.call_wire h hX a b _).le⟩

lemma in_wires : InWires s g := by
  intro X hX a
  unfold InRoom
  rw [← Series.lat_wire_zero]
  exact ⟨g.thin_wire h hX 0 a, g.thin_wire h hX a 0⟩

open MeasureTheory

lemma wmetric (hc : (g.model s).OK) : WireMetric (g.model s) := by
  intro X hX a b
  have hw (a b r : ℝ) :
      call ((Figure.wire hX a).pt (g.model s)) ((Figure.wire hX b).pt (g.model s)) r =
      gaussianCall ((b-a)*Real.sqrt X.rate) r :=
    (HeightGroup.strictMono_liftH (H := RealGerm (g.model s).W.U)).injective
      ((Figure.lift_call _ hc _ _ _).trans (g.call_wire h hX a b r))
  rw [Priced.dist_sq]
  simp_rw [hw]
  rw [integral_add (integrableOn_gaussianCall _).integrable (integrableOn_gaussianCall _).integrable,
    integral_gaussianCall, integral_gaussianCall, mul_pow, mul_pow, Real.sq_sqrt hX.hasRate.nonneg]
  ring

end ColdLimit

/-- Assemble through the gauge input to width selection. -/
theorem GaugeExistence.of_estimates [HasInterchange] [MetricLaw] [Agreement] (h : ExteriorCost.SwitchLimit) :
    GaugeExistence := by
  intro _ _ _ v hv hc hs
  obtain ⟨μ,hμ⟩ := hs
  obtain ⟨snow⟩ := PeriodRelations.Score.ColdLimit.nonempty hv hμ
  let g : ColdLimit v := ⟨snow,hv,hc,paint hv hc⟩
  have hok {ι} (s : Season ι) : (g.model s).OK := g.ok (g.in_wires h)
  have hr {ι} (s : Season ι) : Ridge (g.model s) := by
    let := (hok s).basic _
    exact MetricLaw.cold (g.straight (hok s)) (g.wmetric h (hok s))
  exact ⟨⟨gaugeOfTwin hv hc (fun s => g.twin (hok s) (hr s))⟩,
    fun s a => g.warm_ok (hok s) a⟩

end GHZ
end OAI.NumberTheory.Transcendence.Schanuel
end
end
end
