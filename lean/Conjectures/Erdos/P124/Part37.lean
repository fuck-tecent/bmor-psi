import Conjectures.Erdos.P124.Part36
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPFKraftLog
open Finset
open scoped Classical

variable {α : Type} [Fintype α] {m u : ℕ}

lemma epf_mass_on_log (hu : 0 < u) (hv : u ≤ m)
    (F : epfVec epfR (2^m) → ℝ) (hF : ∀ t, 0 ≤ F t)
    (p : epLaw α) (hp : p.mass = 1) (X : α → epfVec epfR (2^m))
    (W : α → ℝ) (L : ℝ)
    (hh : ∀ x, 0 < p.w x → ∀ t, epfCells u t = epfCells u (X x) → Real.exp (W x) ≤ F t)
    (he : ∑ t, F t ≤ Real.exp L) :
    p.H (fun x => epfCells u (X x)) + p.E W + 12*((m-u:ℕ):ℝ)*Real.log 2 ≤ L := by
  let Y x := epfCells u (X x)
  have hc (x) (hx : 0 < p.w x) : ((2:ℝ)^(m-u))^12 * Real.exp (W x) ≤
      epfMassOn u F (Y x) := epf_mass_on_lower hu hv F hF (X x) _ (hh x hx)
  have hn : ∀ z ∈ p.vals Y, 0 < epfMassOn u F z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := p.mem_vals.mp hz
    exact lt_of_lt_of_le (by positivity) (hc _ hx)
  have HH := p.H_le_cost Y (epfMassOn u F) (Real.exp_pos L) hn
    ((epf_mass_on_total u F hF _).trans he)
  have ht := p.E_mono (f:=fun x => Real.log (Real.exp L) - Real.log (epfMassOn u F (Y x)))
    (g:=fun x => L - 12*((m-u:ℕ):ℝ)*Real.log 2 - W x) (by
      intro x hx
      have hh' := Real.log_le_log (by positivity) (hc _ hx)
      rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
        Real.log_exp] at hh'
      rw [Real.log_exp]
      push_cast at hh'
      linarith)
  conv_rhs at ht => rw [epLaw.E_sub,epLaw.E_const,hp,one_mul]
  change p.H Y + _ + _ ≤ _
  linarith

end EPFKraftLog

section EPFKraftTensor
open Finset
open scoped Classical

variable {α : Type} [Fintype α] {m u : ℕ}

lemma epf_tensor_log (hu : 0 < u) (hv : u ≤ m)
    (F : epfVec epfR (2^m) → ℝ) (hF : ∀ t, 0 ≤ F t)
    (G : epfG m → ℝ)
    (p : epLaw α) (hp : p.mass = 1) (X : α → epfG m)
    (W : α → ℝ) (L : ℝ)
    (hh : ∀ x, 0 < p.w x → ∀ t, epfLocation u t = epfLocation u (X x) → Real.exp (W x) ≤ G t)
    (hg : ∀ t, (∀ i, ∃ x, 0 < p.w x ∧ epfLocation u (t i) = epfLocation u (X x)) → 1 ≤ F t)
    (he : ∑ t, (∏ i, G (t i)^12)*F t ≤ Real.exp L) :
    12*p.H (fun x => epfLocation u (X x)) + 144*p.E W +
      12*((m-u:ℕ):ℝ)*Real.log 2 ≤ L := by
  let Q t := (∏ i, G (t i)^12)*F t
  have hn : ∀ t, 0 ≤ Q t := fun t => mul_nonneg
    (prod_nonneg fun _ _ => by positivity) (hF t)
  let Y (x : epfR → α) i := X (x i)
  let V (x : epfR → α) := ∑ i, W (x i)*12
  have hh' (x : epfR → α) (hx : 0 < (p.copies epfR).w x)
      (t : epfVec epfR (2^m)) (ht : epfCells u t = epfCells u (Y x)) :
      Real.exp (V x) ≤ Q t := by
    have hhx := (p.copies_pos _).mp hx
    have hc := hg t fun i => ⟨x i,hhx _,congrFun ht _⟩
    refine le_trans ?_ (le_mul_of_one_le_right
      (show 0 ≤ ∏ i, G (t i)^12 from prod_nonneg fun _ _ => by positivity) hc)
    unfold V; rw [Real.exp_sum]
    apply prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    intro i _
    have hi := hh (x i) (hhx _) (t i) (congrFun ht i)
    simpa only [← Real.exp_nat_mul,Nat.cast_ofNat,mul_comm (12:ℝ)] using
      pow_le_pow_left₀ (Real.exp_pos _).le hi 12
  have ht := epf_mass_on_log hu hv Q hn (p.copies epfR)
    (p.copies_mass epfR hp) Y V L hh' he
  have h₁ := p.copies_H hp epfR (fun x => epfLocation u (X x))
  have h₂ := p.copies_sum hp epfR (fun x => W x * 12)
  change (p.copies epfR).H (fun x => epfCells u (Y x)) = _ at h₁
  rw [h₁] at ht
  change (p.copies epfR).E V = _ at h₂
  rw [h₂,epLaw.E_mul,show Fintype.card epfR = 12 by simp [epfR],Nat.cast_ofNat] at ht
  linarith

end EPFKraftTensor

section EPFGiven
open Finset
open scoped Classical

variable {α β γ : Type} [Fintype α] {p : epLaw α} {Y : α → β} {y : β}

noncomputable def epLaw.given (p : epLaw α) (Y : α → β) (y : β) :=
  (p.slice Y y).scale (1 / p.atom Y y) (div_nonneg zero_le_one (p.atom_nn _ _))

lemma epLaw.given_pos (hy : y ∈ p.vals Y) (x : α) :
    0 < (p.given Y y).w x ↔ Y x = y ∧ 0 < p.w x := by
  have he := one_div_pos.mpr (p.atom_pos_of_mem hy)
  simp only [given,scale]
  rw [← p.slice_pos]
  first | exact mul_pos_iff_of_pos_left he | exact mul_pos_iff_of_pos_right he

lemma epLaw.given_w (hy : y ∈ p.vals Y) (x : α) :
    p.atom Y y * (p.given Y y).w x = (p.slice Y y).w x := by
  have he := p.atom_pos_of_mem hy
  simp only [given,scale]
  field_simp

lemma epLaw.given_E (hy : y ∈ p.vals Y) (f : α → ℝ) :
    p.atom Y y * (p.given Y y).E f = (p.slice Y y).E f := by
  simp only [E,mul_sum,← mul_assoc,epLaw.given_w hy]

lemma epLaw.given_mass (hy : y ∈ p.vals Y) : (p.given Y y).mass = 1 := by
  have he := epLaw.given_E hy fun _ => 1
  simp only [E_const,mul_one,mass_slice] at he
  exact mul_left_cancel₀ (p.atom_pos_of_mem hy).ne' (he.trans (mul_one _).symm)

lemma epLaw.given_atom (hy : y ∈ p.vals Y) (X : α → γ) (z : γ) :
    p.atom Y y * (p.given Y y).atom X z = (p.slice Y y).atom X z := by
  simp only [atom,mass,slice,mul_sum,mul_ite,mul_zero]
  apply sum_congr rfl
  intro x _
  split
  next => exact epLaw.given_w hy x
  next => rfl

lemma epLaw.given_H (hy : y ∈ p.vals Y) (X : α → γ) :
    p.atom Y y * (p.given Y y).H X = (p.slice Y y).H X := by
  unfold H
  rw [epLaw.given_E hy]
  apply epLaw.E_congr
  intro x hx
  have hx' := (epLaw.given_pos hy _).mpr ((p.slice_pos _ _ _).mp hx)
  rw [epLaw.given_mass hy,mass_slice,← epLaw.given_atom hy,
    Real.log_mul (p.atom_pos_of_mem hy).ne' ((p.given Y y).atom_pos _ hx').ne',Real.log_one]
  ring

lemma epLaw.given_avg (p : epLaw α) (Y : α → β) (f : α → ℝ) :
    p.E (fun x => (p.given Y (Y x)).E f) = p.E f := by
  rw [p.E_eq_sum Y (fun y => (p.given Y y).E f),← p.sum_slice_E Y f]
  exact sum_congr rfl fun _ hy => epLaw.given_E hy _

lemma epLaw.given_avg_H (p : epLaw α) (Y : α → β) (X : α → γ) :
    p.E (fun x => (p.given Y (Y x)).H X) = p.Hc X Y := by
  rw [p.E_eq_sum Y (fun y => (p.given Y y).H X),p.Hc_eq_sum X Y]
  exact sum_congr rfl fun _ hy => epLaw.given_H hy _

end EPFGiven

section EPFLogScale
open Finset
open scoped Classical

variable {B : Finset ℕ} {a l u m L : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {D E : ℝ} {T : ℕ → ℝ}

noncomputable def epfRelCost (B : Finset ℕ) (T : ℕ → ℝ) :=
  Real.log (16^Fintype.card B * max 1 (T 4) * 128)

lemma epf_moment_scale_log (ha : a ≤ l) (hl : l ≤ u) (B : Finset ℕ)
    (m : ℕ) (T : ℕ → ℝ) :
    Real.log (epfMomentScale T (2^m) a l u B) =
      12 * (epfRelCost B T + ((m:ℝ)+2*u-3*l)*Real.log 2) := by
  have ht : 0 < max 1 (T 4) := one_pos.trans_le (le_max_left _ _)
  simp only [epfMomentScale,epfLiftCount,epfRelCost,show (2:ℕ)*2=4 by norm_num,Nat.cast_pow,
    Nat.cast_ofNat,Real.log_pow]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow,Nat.cast_mul,Nat.cast_sub ha,Nat.cast_sub hl,Nat.cast_ofNat]
  ring

lemma epf_moment_scale_pos (B : Finset ℕ) (m : ℕ) (T : ℕ → ℝ) (a l u : ℕ) :
    0 < epfMomentScale T (2^m) a l u B := by
  have ht : 0 < max 1 (T (2*2)) := one_pos.trans_le (le_max_left _ _)
  unfold epfMomentScale epfLiftCount
  positivity

lemma epf_scale_ceiling (ha : a ≤ l) (hl : l ≤ u) (B : Finset ℕ)
    (m : ℕ) (T : ℕ → ℝ) (D E : ℝ)
    {A : ℝ} (hn : 0 ≤ A) (he : A ≤ Real.exp E) :
    A^144 * (epfMomentScale T (2^m) a l u B * Real.exp D) ≤
      Real.exp (144*E + 12*(epfRelCost B T + ((m:ℝ)+2*u-3*l)*Real.log 2) + D) := by
  rw [Real.exp_add,Real.exp_add,← epf_moment_scale_log ha hl,
    Real.exp_log (epf_moment_scale_pos _ _ _ _ _ _),
    show (144:ℝ) = (↑(144:ℕ):ℝ) by norm_num,Real.exp_nat_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn he 144)
    (mul_nonneg (epf_moment_scale_nn _ _ _ _ _ _) (Real.exp_pos _).le)

end EPFLogScale

section EPFWitness
open Finset
open scoped Classical

variable {B : Finset ℕ} {a l u m L : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {D : ℝ}

def epfPhysical (hm : 2^m ∣ L) (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (l u : ℕ)
    (X : ℝ → Prop) (P : epfG m → Prop) (D : ℝ) : Prop :=
  ∃ (f : epfSigned (epfDeck B L)) (g : epfSigned (epfTray B L))
    (F : epfVec epfR (2^m) → ℝ),
    epfLiftDom f 6 (2^u) ∧ (∀ x, f.w x ≠ 0 → epfMesh B l x) ∧
    (∀ t, P t → epfPattern hm f t = epfPoly B p l u t) ∧
    epfMaskData g l u ∧ epfBox (epfLiftLaw hm f.p g.p) (2^l) (Real.exp D) ∧
    (∀ t, epfMaskPattern hm g t = F t) ∧ (∀ t, 0 ≤ F t) ∧
    ∀ t, (∀ i, ∃ x, X x ∧ |epfAngle (t i)-x| * 2^u ≤ 1) → 1 ≤ F t

lemma epfPhysical.mono {X X' : ℝ → Prop} {P P' : epfG m → Prop} {D' : ℝ}
    (h : epfPhysical hm B p l u X P D)
    (hx : ∀ x, X' x → X x) (hp : ∀ x, P' x → P x)
    (hd : D ≤ D') : epfPhysical hm B p l u X' P' D' := by
  obtain ⟨f,g,F,hf,hf',he,hg,hb,hF,hF',hw⟩ := h
  refine ⟨f,g,F,hf,hf',fun t ht => he t (hp t ht),hg,
    hb.mono (Real.exp_le_exp.mpr hd),hF,hF',fun t ht => hw t fun i => ?_⟩
  obtain ⟨x,hx',hi⟩ := ht i
  exact ⟨x,hx _ hx',hi⟩

noncomputable def epfCentral (m a : ℕ) :=
  univ.filter fun t : epfVec epfR (2^m) => epfCube (2*↑(2^m:ℕ)/(2:ℝ)^a) t

lemma epf_central_capture {x t : epfG m} (ha : a ≤ u)
    (h : |epfAngle x| * 2^a ≤ 1) (ht : epfLocation u t = epfLocation u x) :
    epfLen t ≤ 2*↑(2^m:ℕ)/(2:ℝ)^a := by
  have he := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two ha)
    (abs_nonneg _)).trans (epf_cell_span ht)
  have he' : |epfAngle t| * 2^a ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_right (abs_sub_abs_le_abs_sub (epfAngle t) (epfAngle x))
      (show (0:ℝ) ≤ 2^a by positivity)
    linarith
  rw [epf_angle_abs,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at he'
  rw [le_div_iff₀ (by positivity),Nat.cast_pow,Nat.cast_ofNat]
  exact he'

end EPFWitness

section EPFJointLog
open Finset
open scoped Classical

variable {B : Finset ℕ} {a l u m L : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {D E : ℝ} {T : ℕ → ℝ}
    {α : Type} [Fintype α] {q : epLaw α} {f : epfSigned (epfDeck B L)}

lemma epf_joint_log (hb : epfModel B p)
    (hr : epfMomentReady B T a l u (2^m) L)
    (hu : 0 < u) (hv : u ≤ m)
    (hf : epfLiftDom f 6 (2^u)) (hh : ∀ x, f.w x ≠ 0 → epfMesh B l x)
    {g : epfSigned (epfTray B L)} (hg : epfMaskData g l u)
    (hp : epfBox (epfLiftLaw hm f.p g.p) (2^l) (Real.exp D))
    (F : epfVec epfR (2^m) → ℝ)
    (he : ∀ t, epfMaskPattern hm g t = F t) (hF : ∀ t, 0 ≤ F t)
    (P : epLaw (epfSlip (2^m))) (hP : P.mass ≤ Real.exp E)
    (hq : q.mass = 1) (X : α → epfG m) (W : α → ℝ)
    (hx : ∀ x, 0 < q.w x → |epfAngle (X x)| * 2^a ≤ 1)
    (hmatch : ∀ t, (∀ i, ∃ x, 0 < q.w x ∧ epfLocation u (t i) = epfLocation u (X x)) →
      1 ≤ F t)
    (hw : ∀ x, 0 < q.w x → ∀ t, epfLocation u t = epfLocation u (X x) →
      Real.exp (W x) ≤ P.E (epfShift hm l u f t)) :
    12*q.H (fun x => epfLocation u (X x)) + 144*q.E W +
      12*((m-u:ℕ):ℝ)*Real.log 2 ≤
        144*E + 12*(epfRelCost B T + ((m:ℝ)+2*u-3*l)*Real.log 2) + D := by
  let S := epfCentral m a
  let K t := if t ∈ S then F t else 0
  refine epf_tensor_log hu hv K (fun t => by unfold K; split; exact hF _; exact le_rfl)
    (fun t => P.E (epfShift hm l u f t)) q hq X W _ hw ?_ ?_
  · intro t ht
    have hc : t ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro i
      obtain ⟨x,hq',h⟩ := ht i
      exact epf_central_capture (hr.low.trans hr.high) (hx x hq') h
    simpa only [K,if_pos hc] using hmatch t ht
  have hh' := epf_tilt_power hb hr hf hh hg hp F he hF S
    (fun _ ht => (mem_filter.mp ht).2) P
  simp only [K,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  exact hh'.trans (epf_scale_ceiling hr.low hr.high B m T D E P.mass_nn hP)

end EPFJointLog

section EPFPayLog
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i k l u m L s : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {D E τ : ℝ} {T : ℕ → ℝ}
    {α : Type} [Fintype α] {q : epLaw α} {f : epfSigned (epfDeck B L)}

lemma epf_bill_law_log {A : ℝ} (hl : l ≤ u) (hs : 6 ≤ s) (hA : 0 < A)
    (R : epfG m → ℂ) (hR : epfBudget (2^u) (fun x => ‖epfCoeff R x‖) ≤ A) :
    (epfBillLaw l u s (m-l) R).mass ≤
      Real.exp (Real.log (256*2^u*2^(m-l)*A)) := by
  rw [Real.exp_log (by positivity)]
  exact (epf_bill_law_mass hl hs (m-l) R).trans
    (mul_le_mul_of_nonneg_left hR (by positivity))

lemma epf_pay_log {A C X Y Z D E L : ℝ} (ha : 0 < A) (hc : 0 < C) (hd : 0 < D)
    (hl : l ≤ u) (hm : u ≤ m)
    (hh : 12*Y + 144*(Real.log ((2^m*D)/C) - Z + X) + 12*((m-u:ℕ):ℝ)*Real.log 2 ≤
        144*Real.log (256*2^u*2^(m-l)*A) +
          12*(L + ((m:ℝ)+2*u-3*l)*Real.log 2) + E) :
    144*X-144*Z+12*Y ≤
      E + 180*((u-l:ℕ):ℝ)*Real.log 2 + 144*Real.log (256*C*A/D) + 12*L := by
  rw [Real.log_div (by positivity) hc.ne',Real.log_mul (by positivity) hd.ne',
    Real.log_mul (by positivity) ha.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hh
  rw [Real.log_div (by positivity) hd.ne',Real.log_mul (by positivity) ha.ne',
    Real.log_mul (by positivity) hc.ne']
  simp only [Real.log_pow,Nat.cast_sub hm,Nat.cast_sub (hl.trans hm)] at hh
  rw [Nat.cast_sub hl]
  linarith

end EPFPayLog

section EPFLowLog
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i k l u m L s : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {D E τ : ℝ} {T : ℕ → ℝ}
    {α : Type} [Fintype α] {q : epLaw α} {f : epfSigned (epfDeck B L)}

def epfPacketSet (m l : ℕ) (z : ℤ) := {t : epfG m | epfLocation l t = z}

noncomputable def epfPurchase (q : epLaw α) (X : α → epfG m)
    (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ : ℝ) (a l : ℕ) (C : ℝ) (x : α) :=
  Real.log C +
  Real.log (q.atom (fun y => epfLocation l (X y)) (epfLocation l (X x))) +
  epfPrice B p τ a l (epfAngle (X x))

lemma epf_purchase_mean (hq : q.mass = 1) (X : α → epfG m)
    (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ : ℝ) (a l : ℕ) (C : ℝ) :
    q.E (epfPurchase q X B p τ a l C) =
      Real.log C - q.H (fun x => epfLocation l (X x)) +
      q.E (fun x => epfPrice B p τ a l (epfAngle (X x))) := by
  unfold epfPurchase
  rw [epLaw.E_add,epLaw.E_add,epLaw.H,epLaw.E_sub]
  simp only [epLaw.E_const,hq,one_mul,Real.log_one,zero_sub,sub_neg_eq_add]

lemma epf_purchase_low (h : epfLowData B p τ i a l u m k s) (hD : 0 < D)
    (R : epfG m → ℂ) (X : α → epfG m)
    (hbill : ∀ x, 0 < q.w x →
      D*q.atom (fun y => epfLocation l (X y)) (epfLocation l (X x)) ≤
      epfBill (1:epfG m) (2*s) (m-l)
        (fun t => epfPoly B p i l t * epfPattern hm f t * R t)
        (epfPacketSet m l (epfLocation l (X x)))) :
    ∀ x, 0 < q.w x → ∀ t, epfLocation u t = epfLocation u (X x) →
      Real.exp (epfPurchase q X B p τ a l (D/epfShiftCost B τ i k s) x) ≤
        (epfBillLaw l u s (m-l) R).E (epfShift hm l u f t) := by
  intro x hx t ht
  have hc : epfLocation l t = epfLocation l (X x) := epf_cell_mono h.right ht
  have hl := h.right.trans h.room
  have hJ : ∀ r ∈ epfPacketSet m l (epfLocation l (X x)),
      epfLen (r-t) ≤ (2:ℝ)^(m-l) :=
    fun r hr => epf_location_close hl ((show epfLocation l r = _ from hr).trans hc.symm)
  have he := (hbill x hx).trans (epf_low_bill h (epf_location_close hl hc) hJ hm f R)
  have hp := epf_shiftcost_pos B τ i k s
  rw [epfPurchase,Real.exp_add,Real.exp_add,Real.exp_log (div_pos hD hp),
    Real.exp_log (q.atom_pos (fun y => epfLocation l (X y)) hx)]
  rw [Real.exp_neg] at he
  field_simp at he ⊢
  linarith

end EPFLowLog

section EPFClassLog
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i k l u m L s : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {D E τ : ℝ} {T : ℕ → ℝ}
    {α : Type} [Fintype α] {q : epLaw α} {f : epfSigned (epfDeck B L)}

lemma epf_class_log {A : ℝ} (h : epfLowData B p τ i a l u m k s)
    (hu : 0 < u) (hr : epfMomentReady B T a l u (2^m) L)
    (hD : 0 < D) (hA : 0 < A) (R : epfG m → ℂ)
    (hR : epfBudget (2^u) (fun x => ‖epfCoeff R x‖) ≤ A)
    (hq : q.mass = 1) (X : α → epfG m)
    (hx : ∀ x, 0 < q.w x → |epfAngle (X x)| * 2^a ≤ 1)
    (hbill : ∀ x, 0 < q.w x →
      2^m*D*q.atom (fun y => epfLocation l (X y)) (epfLocation l (X x)) ≤
      epfBill (1:epfG m) (2*s) (m-l)
        (fun t => epfPoly B p i l t * epfPoly B p l u t * R t)
        (epfPacketSet m l (epfLocation l (X x))))
    {Y : ℝ → Prop} {P : epfG m → Prop}
    (hy : ∀ x, 0 < q.w x → Y (epfAngle (X x))) (hP : ∀ t, R t ≠ 0 → P t)
    (H : epfPhysical hm B p l u Y P E) :
    144*q.E (fun x => epfPrice B p τ a l (epfAngle (X x))) -
      144*q.H (fun x => epfLocation l (X x)) + 12*q.H (fun x => epfLocation u (X x)) ≤
      E + 180*((u-l:ℕ):ℝ)*Real.log 2 +
        144*Real.log (256*epfShiftCost B τ i k s*A/D) + 12*epfRelCost B T := by
  obtain ⟨f,g,F,hf,hf',he,hg,hb,hF,hF',hw⟩ := H
  have he' : (fun t => epfPoly B p i l t * epfPoly B p l u t * R t) =
      fun t => epfPoly B p i l t * epfPattern hm f t * R t := by
    funext t
    rcases eq_or_ne (R t) 0 with hz|hz
    · simp [hz]
    rw [he _ (hP t hz)]
  rw [he'] at hbill
  have h₁ := epf_purchase_low h (D:=2^m*D) (by positivity) R X hbill
  have h₂ := epf_bill_law_log h.right h.decay hA R hR
  have h₃ := epf_joint_log h.model hr hu h.room hf hf' hg hb F hF hF' _ h₂ hq X _
    hx (fun t ht => hw t (fun i => by
      obtain ⟨x,hx',hi⟩ := ht i
      exact ⟨_,hy _ hx',epf_cell_span hi⟩)) h₁
  rw [epf_purchase_mean hq] at h₃
  exact epf_pay_log hA (epf_shiftcost_pos _ _ _ _ _) hD h.right h.room h₃

end EPFClassLog

section EPFStoryAtom
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ : ℝ} {Ω β : Type} [Fintype Ω] {M : Ω → β} {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}

variable (s : epfStory Ω B a K n m r v F D C δ)

noncomputable def epfStory.loc (j : ℕ) (x : Ω) := epfLocation (v j) (s.x x)
noncomputable def epfStory.theta (x : Ω) := epfAngle (s.x x)
noncomputable def epfStory.value (p : ℕ → ℕ → ℝ) (τ : ℝ) (j : ℕ) (x : Ω) :=
  epfPrice B p τ a (v j) (s.theta x)
noncomputable def epfStory.label (j : ℕ) (x : Ω) := s.y x j

def epfStory.metadata (M : Ω → β) (j : ℕ) :=
  ∀ i ≤ j, s.p.Ref M (s.label i)

def epfStory.restricted (M : Ω → β) (ω : Ω) (t : ℝ) : Prop :=
  ∃ x, 0 < s.p.w x ∧ M x=M ω ∧ t=s.theta x

def epfStory.path (j : ℕ) (ω : Ω) (t : epfG m) : Prop :=
  epfSupport B a (v j) (epfAngle t) ⊆ s.clock ω j

lemma epfStory.atom (hd : 0 < D) (hj : j < n) (hw : 0 < s.p.w ω)
    (hM : s.metadata M (j+1)) :
    ∀ x, 0 < (s.p.given M (M ω)).w x →
     D * s.p.atom M (M ω) *
       (s.p.given M (M ω)).atom (s.loc j) (s.loc j x) ≤
     epfBill 1 r (m-v j) (fun t => F t * epfJointMask s.q (s.y ω) (j+2) t)
       (epfPacketSet m (v j) (s.loc j x)) := by
  intro x _
  rw [mul_assoc,epLaw.given_atom (s.p.mem_vals_of_pos M hw)]
  refine le_trans ?_ (s.bound j hj ω hw _)
  apply mul_le_mul_of_nonneg_left _ hd.le
  let L := s.loc j
  let J := epfPacketSet m (v j) (L x)
  have he : (s.p.slice M (M ω)).atom L (L x) =
      s.p.E (fun y => if M y=M ω ∧ L y=L x then 1 else 0) := by
    simp only [epLaw.atom,epLaw.mass,epLaw.E,epLaw.slice]
    apply sum_congr rfl
    intro y _
    by_cases h : M y = M ω <;> by_cases g : L y=L x <;> simp [h,g]
  rw [he]
  apply s.p.E_mono
  intro y hy
  split
  next h =>
    have hh : ∀ i ≤ j+1, s.y y i = s.y ω i := fun i hi => hM i hi _ _ hy hw h.1
    rw [if_pos ⟨hh,h.2⟩]
  next => split <;> norm_num

end EPFStoryAtom

section EPFStoryTail
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ : ℝ} {Ω β : Type} [Fintype Ω] {M : Ω → β} {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}

abbrev epfStudy (Ω : Type) [Fintype Ω] (B : Finset ℕ) (i a K n m r : ℕ)
    (v : ℕ → ℕ) (G : ℕ → epfG m → ℝ) (V : epfG m → ℂ) (D C δ : ℝ) :=
  epfStory Ω B a K n m (2*r) v (fun t => epfFT (G i) t * V t) (2^m*D) C δ

variable (s : epfStudy Ω B i a K n m r v G V D C δ)

noncomputable def epfTail (s : epfStudy Ω B i a K n m r v G V D C δ)
    (j : ℕ) (ω : Ω) (t : epfG m) :=
  (V t * epfJointMask s.q (s.y ω) (j+2) t) * epfFT (G (v (j+1))) t

lemma epf_tail_path (hj : j < n) (hw : 0 < s.p.w ω)
    (t : epfG m) (ht : epfTail s j ω t ≠ 0) : s.path (j+1) ω t := by
  have h := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2
  unfold epfJointMask at h
  have hh := prod_ne_zero_iff.mp h ⟨j+1,Nat.lt_succ_self _⟩ (mem_univ _)
  exact (s.q (j+1)).cover _ (s.choice _ hw _ hj).1 _ hh

lemma epf_tail_eq (h : epfLowData B p τ i a (v j) (v (j+1)) m k r)
    (H : epfInput B p i a K (v 0) (v n) m D A G V)
    (hv : Monotone v) (hj : j < n) (ω : Ω) :
    (fun t => epfFT (G i) t * V t * epfJointMask s.q (s.y ω) (j+2) t) =
      fun t => epfPoly B p i (v j) t * epfPoly B p (v j) (v (j+1)) t *
        epfTail s j ω t := by
  funext t
  conv_lhs =>
    lhs
    lhs
    rw [H.cyclic.con _ (v (j+1)) le_rfl (h.initial.trans h.right) (hv hj),
      epf_con_ft,epf_poly_split h.model h.initial h.right]
  unfold epfTail
  ring

lemma epf_tail_budget (H : epfInput B p i a K (v 0) (v n) m D A G V)
    (hv : Monotone v) (hj : j < n) (hw : 0 < s.p.w ω) (hd : 0 < δ) :
    epfBudget (2^(v (j+1))) (fun x => ‖epfCoeff (epfTail s j ω) x‖) ≤
      (2^65 * Real.exp (s.pay ω (j+2))) * (epfInit B * epfMax A (v (j+1))) := by
  have h₁ := H.stable _ (hv (Nat.zero_le _)) (hv (show j+1 ≤ n from hj))
  have h₂ := s.stable hw hj hv hd
  refine (epf_stable_budget (h₁.mul h₂ (by positivity)) (by positivity)
    _ (H.cyclic.nn _)).trans ?_
  exact mul_le_mul_of_nonneg_left (H.budget _ (hv (Nat.zero_le _)) (hv hj)) (by positivity)

end EPFStoryTail

section EPFStoryFiber
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ : ℝ} {Ω β : Type} [Fintype Ω] {M : Ω → β} {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L} {E : ℝ}

noncomputable def epfFixedFee (B : Finset ℕ) (τ : ℝ) (i k r : ℕ) (T : ℕ → ℝ) :=
  144*Real.log (256*epfShiftCost B τ i k r*2^65*epfInit B) + 12*epfRelCost B T

set_option maxRecDepth 4096 in
lemma epf_fee_eq (B : Finset ℕ) (τ : ℝ) (i k r : ℕ) (T : ℕ → ℝ) (e : ℝ)
    {A D a : ℝ} (ha : 0 < A) (hd : 0 < D) (hw : 0 < a) :
    144*Real.log (256*epfShiftCost B τ i k r *
        (2^65*Real.exp e * (epfInit B * A)) / (D*a)) + 12*epfRelCost B T =
      epfFixedFee B τ i k r T + 144*(e + Real.log (A/D) - Real.log a) := by
  let K := 256*epfShiftCost B τ i k r*2^65*epfInit B
  have hp := epf_shiftcost_pos B τ i k r
  have hK : 0 < K := by unfold K epfInit; positivity
  have he : 256*epfShiftCost B τ i k r *
      (2^65*Real.exp e * (epfInit B * A)) / (D*a) = K * Real.exp e * (A/D) / a := by
    unfold K
    ring
  rw [he,Real.log_div (by positivity) hw.ne',
    Real.log_mul (by positivity) (by positivity),Real.log_mul hK.ne' (by positivity),
    Real.log_exp]
  unfold epfFixedFee K
  ring

variable (s : epfStudy Ω B i a K n m r v G V D C δ)

lemma epf_story_fiber (h : epfLowData B p τ i a (v j) (v (j+1)) m k r)
    (H : epfInput B p i a K (v 0) (v n) m D A G V)
    (ha : epfMeans A) (hv : Monotone v) (hj : j < n) (hv' : 0 < v (j+1))
    (hr : epfMomentReady B T a (v j) (v (j+1)) (2^m) L)
    (hd : 0 < δ) (hD : 0 < D) (hw : 0 < s.p.w ω) (hM : s.metadata M (j+1))
    (hP : epfPhysical hm B p (v j) (v (j+1)) (s.restricted M ω) (s.path (j+1) ω) E) :
    let q := s.p.given M (M ω)
    144*q.E (s.value p τ j) - 144*q.H (s.loc j) + 12*q.H (s.loc (j+1)) ≤
      E + 180*((v (j+1)-v j:ℕ):ℝ)*Real.log 2 +
      epfFixedFee B τ i k r T + 144 *
        (s.pay ω (j+2) + Real.log (epfMax A (v (j+1))/D) - Real.log (s.p.atom M (M ω))) := by
  have hx := s.p.mem_vals_of_pos M hw
  have hh := s.atom (by positivity) hj hw hM
  rw [epf_tail_eq s h H hv hj ω] at hh
  have hb := epf_tail_budget s H hv hj hw hd
  have hn := s.p.atom_pos M hw
  have hA := epf_max_pos ha (v (j+1))
  have h₁ := epf_class_log h hv' hr (mul_pos hD hn)
    (by unfold epfInit; positivity) (epfTail s j ω) hb
    (epLaw.given_mass hx) s.x (fun x hq => H.small _
      (mul_ne_zero_iff.mp (s.live x ((epLaw.given_pos hx x).mp hq).2)).2)
    (fun x hq => by rw [← mul_assoc ((2:ℝ)^m)]; exact hh x hq)
    (fun x hq => by
      obtain ⟨he,hx'⟩ := (epLaw.given_pos hx x).mp hq
      exact ⟨x,hx',he,rfl⟩) (epf_tail_path s hj hw) hP
  rw [add_assoc (_ + 180*_*_),epf_fee_eq _ _ _ _ _ _ _ hA hD hn] at h₁
  rw [← add_assoc (_ + 180*_*_)] at h₁
  exact h₁

end EPFStoryFiber

section EPFStoryPaid
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ : ℝ} {Ω β : Type} [Fintype Ω] {M : Ω → β} {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L} {E : ℝ}

variable (s : epfStudy Ω B i a K n m r v G V D C δ)

lemma epf_story_paid (h : epfLowData B p τ i a (v j) (v (j+1)) m k r)
    (H : epfInput B p i a K (v 0) (v n) m D A G V)
    (ha : epfMeans A) (hv : Monotone v) (hj : j < n) (hv' : 0 < v (j+1))
    (hr : epfMomentReady B T a (v j) (v (j+1)) (2^m) L)
    (hd : 0 < δ) (hD : 0 < D) (hM : s.metadata M (j+1))
    (e : Ω → ℝ)
    (hP : ∀ ω, 0 < s.p.w ω → epfPhysical hm B p (v j) (v (j+1))
      (s.restricted M ω) (s.path (j+1) ω)
      (e ω - 180*((v (j+1)-v j:ℕ):ℝ)*Real.log 2)) :
    144*s.p.E (s.value p τ j) - 144*s.p.Hc (s.loc j) M + 12*s.p.Hc (s.loc (j+1)) M ≤
      s.p.E e + epfFixedFee B τ i k r T + 144*
        (s.p.E (fun ω => s.pay ω (j+2)) + Real.log (epfMax A (v (j+1))/D) + s.p.H M) := by
  let Q (x : Ω) := s.p.given M (M x)
  let L' := Real.log (epfMax A (v (j+1))/D)
  have he : s.p.E (fun x => 144*(Q x).E (s.value p τ j) - 144*(Q x).H (s.loc j) +
      12*(Q x).H (s.loc (j+1))) ≤
      s.p.E (fun x => e x + epfFixedFee B τ i k r T + 144 *
        (s.pay x (j+2) + L' - Real.log (s.p.atom M (M x)))) := by
    apply s.p.E_mono
    intro x hx
    have hh := epf_story_fiber s h H ha hv hj hv' hr hd hD hx hM (hP _ hx)
    rw [sub_add_cancel] at hh
    exact hh
  have hh : s.p.H M = -s.p.E (fun x => Real.log (s.p.atom M (M x))) := by
    rw [epLaw.H,epLaw.E_sub,epLaw.E_const,s.mass,Real.log_one,mul_zero,zero_sub]
  rw [hh,← sub_eq_add_neg]
  simp only [Q,epLaw.E_add,epLaw.E_sub,epLaw.mul_E,epLaw.E_const,s.mass,one_mul,
    epLaw.given_avg,epLaw.given_avg_H] at he
  exact he

end EPFStoryPaid
section EPFDisc
open Finset
open scoped Classical

variable {X Y E B L : ℕ → ℝ} {n : ℕ} {R r h : ℝ}

noncomputable def epfAcc (X : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), X i
noncomputable def epfDisc (R : ℝ) (n : ℕ) (X : ℕ → ℝ) :=
  ∑ i ∈ range (n+1), R^i * X i

lemma epf_acc_zero (X : ℕ → ℝ) : epfAcc X 0 = X 0 := by simp [epfAcc]
lemma epf_acc_succ (X : ℕ → ℝ) (n : ℕ) :
    epfAcc X (n+1) = epfAcc X n + X (n+1) := sum_range_succ _ _
lemma epf_disc_zero (R : ℝ) (X : ℕ → ℝ) : epfDisc R 0 X = X 0 := by simp [epfDisc]
lemma epf_disc_succ (R : ℝ) (X : ℕ → ℝ) (n : ℕ) :
    epfDisc R (n+1) X = epfDisc R n X + R^(n+1) * X (n+1) := sum_range_succ _ _

lemma epf_disc_mono (hR : 0 ≤ R) (h : ∀ i ≤ n, X i ≤ Y i) :
    epfDisc R n X ≤ epfDisc R n Y :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (by have := mem_range.mp hi;omega))
    (pow_nonneg hR _)

lemma epf_disc_nn (hR : 0 ≤ R) (h : ∀ i ≤ n, 0 ≤ X i) : 0 ≤ epfDisc R n X :=
  sum_nonneg fun i hi => mul_nonneg (pow_nonneg hR _) (h i (by have := mem_range.mp hi;omega))

lemma epf_disc_first (hR : 0 ≤ R) (h : ∀ i ≤ n, 0 ≤ X i) : X 0 ≤ epfDisc R n X := by
  simpa only [epfDisc,pow_zero,one_mul] using
    (single_le_sum (f:=fun i => R^i * X i) (fun i hi =>
      mul_nonneg (pow_nonneg hR _) (h i (by have := mem_range.mp hi;omega)))
      (mem_range.mpr (Nat.succ_pos n)))

lemma epf_disc_add (R : ℝ) (n : ℕ) (X Y : ℕ → ℝ) :
    epfDisc R n (fun i => X i + Y i) = epfDisc R n X + epfDisc R n Y := by
  simp only [epfDisc,mul_add,sum_add_distrib]

lemma epf_disc_scale (R c : ℝ) (n : ℕ) (X : ℕ → ℝ) :
    epfDisc R n (fun i => c * X i) = c * epfDisc R n X := by
  unfold epfDisc
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma epf_acc_nn (h : ∀ i ≤ n, 0 ≤ X i) : 0 ≤ epfAcc X n :=
  sum_nonneg fun i hi => h i (by have := mem_range.mp hi;omega)

lemma epf_disc_acc_identity (R : ℝ) (X : ℕ → ℝ) (n : ℕ) :
    (1-R)*epfDisc R n (epfAcc X) = epfDisc R n X - R^(n+1)*epfAcc X n := by
  induction n with
  | zero => rw [epf_disc_zero,epf_disc_zero,epf_acc_zero,pow_one];ring
  | succ n ih =>
    rw [epf_disc_succ,mul_add,ih,epf_disc_succ,epf_acc_succ,pow_succ R (n+1)]
    ring

lemma epf_disc_acc (hR : 0 ≤ R) (hR' : R ≤ 2/3) (h : ∀ i ≤ n, 0 ≤ X i) :
    epfDisc R n (epfAcc X) ≤ 3 * epfDisc R n X := by
  have ha (i) (hi : i ≤ n) : 0 ≤ epfAcc X i :=
    epf_acc_nn fun j hj => h j (hj.trans hi)
  have he := epf_disc_acc_identity R X n
  linarith [mul_nonneg (pow_nonneg hR (n+1)) (ha n le_rfl),
    mul_le_mul_of_nonneg_right hR' (epf_disc_nn hR ha)]

end EPFDisc

section EPFTelescope
open Finset
open scoped Classical

variable {X Y E B L : ℕ → ℝ} {n : ℕ} {R r h : ℝ}

lemma epf_telescope_aux (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hR : 1/2 ≤ R) (hR' : R ≤ 2/3) (he : (r+1)*R = r) (hh : 0 < h)
    (hX : ∀ i ≤ n, 0 ≤ X i) (hE : ∀ i ≤ n, 0 ≤ E i)
    (hb : h * X 0 ≤ B 0 + E 0)
    (hc : ∀ j < n, epfAcc B j ≤ r * B (j+1) - h * X (j+1) +
      epfAcc E (j+1) + 144 * L j) :
    h * epfDisc R n X ≤ (r+1)*R^n*epfAcc B n + 3*epfDisc R n (epfAcc E) +
      144 * ∑ j ∈ range n, R^j * L j := by
  induction n with
  | zero =>
    rw [epf_disc_zero,epf_disc_zero,epf_acc_zero,epf_acc_zero,pow_zero,range_zero,
      sum_empty]
    linarith [mul_nonneg hh.le (hX _ le_rfl),
      mul_le_mul_of_nonneg_left hb (show 0 ≤ r+1 by linarith),
      mul_le_mul_of_nonneg_right hr (mul_nonneg hh.le (hX _ le_rfl)),
      mul_le_mul_of_nonneg_right hr' (hE _ le_rfl)]
  | succ n ih =>
    specialize ih (fun i hi => hX i (by omega)) (fun i hi => hE i (by omega))
      (fun i hi => hc i (by omega))
    have hr₀ : 0 ≤ R := by linarith
    have hp := pow_nonneg hr₀ n
    have hx := hX (n+1) le_rfl
    have hy := epf_acc_nn hE
    have hb' := mul_le_mul_of_nonneg_left (hc n (Nat.lt_succ_self _)) hp
    have he' : (r+1)*R^(n+1) = r*R^n := by
      rw [pow_succ,show (r+1)*(R^n*R) = (r+1)*R*R^n by ring,he]
    rw [epf_disc_succ,epf_disc_succ,sum_range_succ,he',epf_acc_succ,pow_succ]
    linarith only [ih,hb',
      mul_le_mul_of_nonneg_right (show R ≤ 1 by linarith) (mul_nonneg hp (mul_nonneg hh.le hx)),
      mul_le_mul_of_nonneg_right (show 1 ≤ 3 * R by linarith) (mul_nonneg hp hy)]

lemma epf_telescope (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hR : 1/2 ≤ R) (hR' : R ≤ 2/3) (he : (r+1)*R = r) (hh : 0 < h)
    (hX : ∀ i ≤ n, 0 ≤ X i) (hE : ∀ i ≤ n, 0 ≤ E i)
    (hb : h * X 0 ≤ B 0 + E 0) (hB : epfAcc B n ≤ 144 * epfAcc X n)
    (hc : ∀ j < n, epfAcc B j ≤ r * B (j+1) - h * X (j+1) +
      epfAcc E (j+1) + 144 * L j) :
    h * epfDisc R n X ≤ 432 * R^n * epfAcc X n + 9 * epfDisc R n E +
      144 * ∑ j ∈ range n, R^j * L j := by
  have hh' := epf_telescope_aux hr hr' hR hR' he hh hX hE hb hc
  have hr₀ : 0 ≤ R := by linarith
  have ht := mul_le_mul_of_nonneg_left hB
    (show 0 ≤ (r+1)*R^n from mul_nonneg (by linarith) (pow_nonneg hr₀ _))
  linarith only [hh',ht,epf_disc_acc hr₀ hR' hE,
    mul_le_mul_of_nonneg_right hr' (mul_nonneg (pow_nonneg hr₀ n) (epf_acc_nn hX))]

end EPFTelescope

section EPFSpend
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω] {M : ℕ → Ω → β} {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

variable (s : epfStory Ω B a K n m r v F D C δ)

def epfBegin (a : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | j+1 => v j

lemma epf_begin_le (hv : Monotone v) (ha : a ≤ v 0) (j : ℕ) :
    epfBegin a v j ≤ v j := by
  cases j with
  | zero => exact ha
  | succ j => exact hv (Nat.le_succ j)

noncomputable def epfStory.spend (j : ℕ) := s.p.E (fun ω => s.k ω j)
noncomputable def epfStory.fuel (p : ℕ → ℕ → ℝ) (τ : ℝ) (j : ℕ) :=
  s.p.E (fun ω => epfPrice B p τ (epfBegin a v j) (v j) (s.theta ω))
noncomputable def epfStory.news (M : ℕ → Ω → β) : ℕ → ℝ
  | 0 => s.p.Hc (s.loc 0) (M 0)
  | j+1 => s.p.Hc (s.loc (j+1)) (M (j+1)) - s.p.Hc (s.loc j) (M (j+1))

lemma epfStory.spend_ge (hj : j ≤ n) : (K:ℝ) ≤ s.spend j := by
  have hh : s.p.E (fun _ => (K:ℝ)) ≤ s.spend j :=
    s.p.E_mono fun x hx => Nat.cast_le.mpr ((s.q j).lower _ (s.choice x hx j hj).1)
  simpa only [epLaw.E_const,s.mass,one_mul] using hh

lemma epfStory.spend_nn (j : ℕ) (hj : j ≤ n) : 0 ≤ s.spend j :=
  (Nat.cast_nonneg K).trans (s.spend_ge hj)

lemma epfStory.pay_acc (j : ℕ) :
    s.p.E (fun ω => s.pay ω (j+1)) = 16*δ*epfAcc s.spend j := by
  unfold epfStory.pay epfAcc
  rw [s.p.E_sum _ (fun i ω => 16*δ*s.k ω i),mul_sum]
  exact sum_congr rfl fun i _ => s.p.mul_E _ _

lemma epfStory.fuel_acc (hb : epfModel B p) (hv : Monotone v) (ha : a ≤ v 0) (j : ℕ) :
    epfAcc (s.fuel p τ) j = s.p.E (s.value p τ j) := by
  induction j with
  | zero => rw [epf_acc_zero];rfl
  | succ j ih =>
    rw [epf_acc_succ,ih,epfStory.fuel,← epLaw.E_add]
    exact s.p.E_congr fun _ _ =>
      (epf_price_add hb (ha.trans (hv (Nat.zero_le j))) (hv (Nat.le_succ j))).symm

lemma epfStory.fuel_nn (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1) (j : ℕ) :
    0 ≤ s.fuel p τ j := by
  rw [← s.p.E_zero]
  exact s.p.E_mono fun _ _ => epf_price_nn hb ht ht' _ _ _

lemma epfStory.news_nn (hv : Monotone v) (M : ℕ → Ω → β) (j : ℕ) : 0 ≤ s.news M j := by
  cases j with
  | zero => exact s.p.Hc_nn _ _
  | succ j =>
    exact sub_nonneg.mpr (s.p.Hc_le_of_ref (fun _ _ _ _ h =>
      epf_cell_mono (hv (Nat.le_succ j)) (congrArg Prod.snd h)))

lemma epfStory.news_acc (hM : ∀ i < n, s.p.Ref (M (i+1)) (M i))
    (j : ℕ) (hj : j ≤ n) : s.p.Hc (s.loc j) (M j) ≤ epfAcc (s.news M) j := by
  induction j with
  | zero => rw [epf_acc_zero,epfStory.news]
  | succ j ih =>
    rw [epf_acc_succ,epfStory.news]
    have hh := (s.p.Hc_antitone (s.loc j) (hM j hj)).trans (ih (by omega))
    linarith

end EPFSpend

section EPFFuel
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω] {M : ℕ → Ω → β} {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

variable (s : epfStudy Ω B i a K n m r v G V D C δ)

variable {c : ℝ}

def epfLum (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ c : ℝ) :=
  ∀ (u v : ℕ) (x : ℝ), c * (epfSupport B u v x).card ≤ epfPrice B p τ u v x

lemma epfStory.nonzero (hω : 0 < s.p.w ω) : V (s.x ω) ≠ 0 :=
  right_ne_zero_of_mul (s.live ω hω)

lemma epfStory.ignition (H : epfInput B p i a K (v 0) (v n) m D A G V)
    (hc : 0 < c) (hl : epfLum B p τ c) : c*K ≤ s.fuel p τ 0 := by
  have hh : s.p.E (fun _ => c*K) ≤ s.fuel p τ 0 :=
    s.p.E_mono fun x hx => (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (H.active _ (s.nonzero hx))) hc.le).trans (hl a (v 0) (s.theta x))
  simpa only [epLaw.E_const,s.mass,one_mul] using hh

lemma epfStory.charge (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hv : Monotone v) (ha : a ≤ v 0)
    (H : epfInput B p i a K (v 0) (v n) m D A G V)
    (hc : 0 < c) (hl : epfLum B p τ c) (hj : j ≤ n) :
    c*s.spend j ≤ 3 * epfAcc (s.fuel p τ) j := by
  have hx : c*s.spend j ≤ c*K + 2*s.p.E (s.value p τ j) := by
    have hh : s.p.E (fun x => c*s.k x j) ≤
        s.p.E (fun x => c*K + 2*s.value p τ j x) := by
      apply s.p.E_mono
      intro x h
      have hh := (s.small h hj (H.small _ (s.nonzero h))).2.1
      have hl' : c * (epfSupport B a (v j) (epfAngle (s.x x))).card ≤ s.value p τ j x :=
        hl _ _ _
      linarith only [mul_le_mul_of_nonneg_left hh hc.le,hl']
    simpa only [epfStory.spend,epLaw.E_add,epLaw.mul_E,epLaw.E_const,s.mass,one_mul] using hh
  have h₀ : s.fuel p τ 0 ≤ epfAcc (s.fuel p τ) j :=
    single_le_sum (f:=s.fuel p τ) (fun i _ => s.fuel_nn hb ht ht' i)
      (mem_range.mpr (Nat.succ_pos j))
  rw [← s.fuel_acc hb hv ha] at hx
  linarith only [hx,h₀,s.ignition H hc hl]

lemma epfStory.charge_disc (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hv : Monotone v) (ha : a ≤ v 0)
    (H : epfInput B p i a K (v 0) (v n) m D A G V)
    (hc : 0 < c) (hl : epfLum B p τ c) (hr : 0 ≤ R) (hr' : R ≤ 2/3) :
    c*epfDisc R n s.spend ≤ 9 * epfDisc R n (s.fuel p τ) := by
  have hh := epf_disc_mono (X:=fun j => c*s.spend j)
    (Y:=fun j => 3 * epfAcc (s.fuel p τ) j) hr
    (fun j hj => s.charge hb ht ht' hv ha H hc hl hj)
  rw [epf_disc_scale,epf_disc_scale] at hh
  linarith only [hh,epf_disc_acc (n:=n) hr hr' (fun j _ => s.fuel_nn hb ht ht' j)]

lemma epfStory.fuel_upper (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hv : Monotone v) (ha : a ≤ v 0) :
    epfAcc (s.fuel p τ) n ≤ B.card * ((v n-a:ℕ):ℝ) * (-Real.log τ) := by
  rw [s.fuel_acc hb hv ha]
  have hh := s.p.E_mono (f:=s.value p τ n)
    (g:=fun _ => B.card * ((v n-a:ℕ):ℝ) * (-Real.log τ))
    (fun _ _ => epf_price_upper hb ht ht' _ _ _)
  simpa only [epLaw.E_const,s.mass,one_mul] using hh

end EPFFuel

section EPFLedger
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω] {M : ℕ → Ω → β} {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

noncomputable def epfAlpha (d : ℕ) : ℝ := if d = 6 then 3/2 else 2
noncomputable def epfTripRatio (α h : ℝ) := (α-h/144)/(α-h/144+1)

structure epfLedger (s : epfStory Ω B a K n m r v F D C δ)
    (p : ℕ → ℕ → ℝ) (τ α h R : ℝ) (hm : 2^m ∣ L) where
  tag : Type
  M : ℕ → Ω → tag
  η : ℕ → ℝ
  lam : ℕ → ℝ
  cap : ℕ → ℝ
  e : ℕ → Ω → ℝ
  step : ∀ j < n, s.p.Ref (M (j+1)) (M j)
  exposed : ∀ j ≤ n, s.metadata (M j) j
  nn : ∀ j ≤ n, 0 ≤ η j
  pos : ∀ j ≤ n, 0 ≤ lam j
  error : epfDisc R n η ≤ δ * epfDisc R n s.spend
  size : ∀ j ≤ n, s.p.H (M j) ≤ epfAcc η j + 5*δ*epfAcc s.spend j
  incoming : ∀ j ≤ n, 2*h*s.fuel p τ j ≤
    144*s.fuel p τ j - 132*s.news M j - lam j + η j
  outgoing : ∀ j ≤ n, cap j + (132*α-12)*s.news M j + α*lam j ≤
    (144*α-2*h)*s.fuel p τ j + η j
  cost : ∀ j < n, s.p.E (e j) ≤ cap (j+1) + epfAcc lam j
  high : ∀ j < n, ∀ ω, 0 < s.p.w ω → epfPhysical hm B p (v j) (v (j+1))
      (s.restricted (M (j+1)) ω) (s.path (j+1) ω)
      (e j ω - 180*((v (j+1)-v j:ℕ):ℝ)*Real.log 2)

def epfLedgerRule (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ α h : ℝ) : Prop :=
  ∀ C δ : ℝ, 1 ≤ C → 0 < δ → ∃ U : ℕ, 1 ≤ U ∧
  ∀ {Ω : Type} [Fintype Ω] {a K n m r : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D : ℝ} {L : ℕ} [NeZero L] (hm : 2^m ∣ L)
    (s : epfStory Ω B a K n m r v F D C δ),
    Monotone v → a ≤ v 0 → U*2^(v n) ≤ 2^m → (U:ℝ)*epfLL (v n-a) ≤ K →
    (∀ b : B, epfQ b (v n) ∣ L) →
    (∀ ω, 0 < s.p.w ω → |s.theta ω| *2^a ≤ 1) →
    Nonempty (epfLedger s p τ α h (epfTripRatio α h) hm)

variable {s : epfStory Ω B a K n m r v F D C δ}
variable (Y : epfLedger s p τ α h R hm)

noncomputable def epfLedger.balance (j : ℕ) :=
  144*s.fuel p τ j - 132*s.news Y.M j - Y.lam j

noncomputable def epfLedger.loss (j : ℕ) :=
  200*Y.η j + (4000*δ)*s.spend j

lemma epfLedger.balance_le (hv : Monotone v) (j : ℕ) (hj : j ≤ n) :
    Y.balance j ≤ 144 * s.fuel p τ j :=
  (sub_le_self _ (Y.pos j hj)).trans
    (sub_le_self _ (mul_nonneg (by norm_num) (s.news_nn hv Y.M j)))

lemma epfLedger.balance_acc (j : ℕ) :
    epfAcc Y.balance j =
      144*s.p.E (s.value p τ j) - 132*epfAcc (s.news Y.M) j - epfAcc Y.lam j
    ↔ epfAcc (s.fuel p τ) j = s.p.E (s.value p τ j) := by
  simp only [epfAcc,epfLedger.balance,sum_sub_distrib,← mul_sum]
  constructor <;> intro hh <;> linarith

end EPFLedger

section EPFLoss
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω] {M : ℕ → Ω → β} {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

variable {s : epfStory Ω B a K n m r v F D C δ}
variable (Y : epfLedger s p τ α h R hm)

lemma epfLedger.loss_nn (hd : 0 < δ) (j : ℕ) (hj : j ≤ n) : 0 ≤ Y.loss j :=
  (add_nonneg) (mul_nonneg (by norm_num) (Y.nn j hj))
    (mul_nonneg (by positivity) (s.spend_nn j hj))

lemma epfLedger.loss_acc (j : ℕ) :
    epfAcc Y.loss j = 200*epfAcc Y.η j + (4000*δ)*epfAcc s.spend j := by
  simp only [epfAcc,epfLedger.loss,sum_add_distrib,← mul_sum]

lemma epfLedger.loss_disc (hR : 0 ≤ R) :
    epfDisc R n Y.loss ≤ 4200*δ*epfDisc R n s.spend := by
  unfold epfLedger.loss
  rw [epf_disc_add,epf_disc_scale,epf_disc_scale]
  linarith only [Y.error]

lemma epfLedger.balance_cap (hv : Monotone v) : epfAcc Y.balance n ≤
    144 * epfAcc (s.fuel p τ) n := by
  unfold epfAcc
  rw [mul_sum]
  exact sum_le_sum fun i hi => Y.balance_le hv i (by have := mem_range.mp hi;omega)

lemma epfLedger.initial (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1) (hd : 0 < δ)
    (hh : 0 < h) : h * s.fuel p τ 0 ≤ Y.balance 0 + Y.loss 0 := by
  have he := Y.incoming 0 (Nat.zero_le n)
  unfold epfLedger.balance epfLedger.loss
  linarith only [he,Y.nn 0 (Nat.zero_le n),
    mul_nonneg hd.le (s.spend_nn 0 (Nat.zero_le n)),mul_nonneg hh.le (s.fuel_nn hb ht ht' 0)]

lemma epfLedger.out_step (hv : Monotone v) (hh : 0 < h) (hj : j ≤ n) :
    Y.cap j - 12*s.news Y.M j ≤
      (α-h/144)*Y.balance j - h*s.fuel p τ j + Y.η j := by
  have hh' := mul_le_mul_of_nonneg_left (Y.balance_le hv j hj) hh.le
  unfold epfLedger.balance at *
  linarith only [hh',Y.outgoing j hj]

lemma epfLedger.spent (hd : 0 < δ) (hj : j ≤ n) :
    Y.η j + 144*(s.p.E (fun ω => s.pay ω (j+1)) + s.p.H (Y.M j)) + δ*K ≤
      epfAcc Y.loss j := by
  rw [s.pay_acc,Y.loss_acc]
  have he : Y.η j ≤ epfAcc Y.η j :=
    single_le_sum (f:=Y.η) (fun i hi => Y.nn i (by have := mem_range.mp hi;omega))
      (mem_range.mpr (Nat.lt_succ_self _))
  have hs : s.spend j ≤ epfAcc s.spend j :=
    single_le_sum (f:=s.spend) (fun i hi => s.spend_nn i (by have := mem_range.mp hi;omega))
      (mem_range.mpr (Nat.lt_succ_self _))
  linarith only [he,Y.nn j hj,Y.size j hj,
    mul_le_mul_of_nonneg_left ((s.spend_ge hj).trans hs) hd.le,
    mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) K)]

end EPFLoss

section EPFRelay
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω] {M : ℕ → Ω → β} {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

noncomputable def epfLogScale (A : ℕ → ℝ) (v : ℕ → ℕ) (D : ℝ) (j : ℕ) :=
  Real.log (epfMax A (v (j+1))/D)

variable {s : epfStudy Ω B i a K n m r v G V D C δ}
variable (Y : epfLedger s p τ α h R hm)

lemma epfLedger.relay
    (hl : epfLowData B p τ i a (v j) (v (j+1)) m k r)
    (H : epfInput B p i a K (v 0) (v n) m D A G V)
    (ha : epfMeans A) (hv : Monotone v) (hv₀ : a ≤ v 0)
    (hj : j < n) (hv' : 0 < v (j+1))
    (hr : epfMomentReady B T a (v j) (v (j+1)) (2^m) L)
    (hd : 0 < δ) (hD : 0 < D) (hh : 0 < h)
    (hfee : epfFixedFee B τ i k r T + 144 * Real.log 2 ≤ δ*K) :
    epfAcc Y.balance j ≤ (α-h/144)*Y.balance (j+1) - h*s.fuel p τ (j+1) +
      epfAcc Y.loss (j+1) + 144 * epfLogScale A v (2*D) j := by
  have hp := epf_story_paid s (hm:=hm) hl H ha hv hj hv' hr hd hD (Y.exposed _ hj)
    (Y.e j) (Y.high j hj)
  have hc := (s.p.Hc_antitone (s.loc j) (Y.step j hj)).trans
    (s.news_acc Y.step j hj.le)
  have hb := (Y.balance_acc j).mpr (s.fuel_acc hl.model hv hv₀ j)
  have hs := Y.spent hd (j:=j+1) hj
  have ho := Y.out_step hv hh (j:=j+1) hj
  have hm' := epf_max_pos ha (v (j+1))
  have hlog : Real.log (epfMax A (v (j+1))/D) =
      epfLogScale A v (2*D) j + Real.log 2 := by
    rw [epfLogScale,Real.log_div hm'.ne' hD.ne',Real.log_div hm'.ne' (by positivity),
      Real.log_mul (by norm_num) hD.ne']
    ring
  have hn : s.news Y.M (j+1) =
      s.p.Hc (s.loc (j+1)) (Y.M (j+1)) - s.p.Hc (s.loc j) (Y.M (j+1)) := rfl
  linarith only [hp,hc,hb,hs,ho,hlog,hn,hfee,Y.cost j hj]

lemma epf_ratio_data (ha : 3/2 ≤ α) (ha' : α ≤ 2) (hh : 0 < h) (hh' : h ≤ 1) :
    1 ≤ α-h/144 ∧ α-h/144 ≤ 2 ∧ 1/2 ≤ epfTripRatio α h ∧ epfTripRatio α h ≤ 2/3 ∧
    epfTripRatio α h < α/(α+1) ∧ (α-h/144+1)*epfTripRatio α h = α-h/144 := by
  have hd : 0 < α-h/144+1 := by linarith
  unfold epfTripRatio
  refine ⟨by linarith,by linarith,(le_div_iff₀ hd).mpr (by linarith),
    (div_le_iff₀ hd).mpr (by linarith),
    (div_lt_div_iff₀ hd (by linarith : 0 < α+1)).mpr (by linarith),?_⟩
  exact mul_div_cancel₀ _ hd.ne'

end EPFRelay

section EPFRelaySum
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω] {M : ℕ → Ω → β} {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

variable {s : epfStudy Ω B i a K n m r v G V D C δ} {c : ℝ}
variable (Y : epfLedger s p τ α h (epfTripRatio α h) hm)

lemma epf_absorb {h c δ X E Z W G K : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hd : 0 < δ) (hd' : 1000000*δ ≤ h*c)
    (hx : 0 ≤ X) (hk : c*K ≤ X) (hw : c*W ≤ 9*X)
    (he : E ≤ 4200*δ*W) (hz : h*X ≤ 432*Z + 9*E + 144*G) :
    h*c*K ≤ 864*Z + 288*G := by
  have hp := mul_le_mul_of_nonneg_left he hc.le
  have hq := mul_le_mul_of_nonneg_left hw hd.le
  have ht := mul_le_mul_of_nonneg_right hd' hx
  have ht' : 18*E ≤ h*X := by
    exact (mul_le_mul_iff_right₀ hc).mp (by linarith only [hp,hq,ht,mul_nonneg hx hd.le])
  linarith only [ht',hz,mul_le_mul_of_nonneg_left hk hh.le]

include Y in
lemma epfLedger.relay_sum
    (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1) (hc : 0 < c)
    (hl : epfLum B p τ c) (ha : epfMeans A)
    (hα : 3/2 ≤ α) (hα' : α ≤ 2) (hh : 0 < h) (hh' : h ≤ 1)
    (hd : 0 < δ) (hd' : 1000000*δ ≤ h*c)
    (hD : 0 < D) (hv : Monotone v) (hv₀ : a ≤ v 0) (hv' : 0 < v 0)
    (H : epfInput B p i a K (v 0) (v n) m D A G V)
    (hlo : ∀ j < n, epfLowData B p τ i a (v j) (v (j+1)) m k r)
    (hr : ∀ j < n, epfMomentReady B T a (v j) (v (j+1)) (2^m) L)
    (hfee : epfFixedFee B τ i k r T + 144 * Real.log 2 ≤ δ*K) :
    h*c*K ≤ 864*(B.card * (-Real.log τ))*(epfTripRatio α h ^ n * ((v n-a:ℕ):ℝ)) +
      288 * ∑ j ∈ range n, epfTripRatio α h ^ j * epfLogScale A v (2*D) j := by
  obtain ⟨hr₁,hr₂,hR₁,hR₂,_,he⟩ := epf_ratio_data hα hα' hh hh'
  have hr₀ : 0 ≤ epfTripRatio α h := by linarith
  have hx (j) (_ : j ≤ n) := s.fuel_nn hb ht ht' j
  have hh₀ := epf_telescope hr₁ hr₂ hR₁ hR₂ he hh hx (Y.loss_nn hd)
    (Y.initial hb ht ht' hd hh) (Y.balance_cap hv)
    (fun j hj => Y.relay (hlo j hj) H ha hv hv₀ hj (hv'.trans_le (hv (Nat.zero_le _)))
      (hr j hj) hd hD hh hfee)
  have he' := epf_absorb hh hc hd hd' (epf_disc_nn hr₀ hx)
    ((s.ignition H hc hl).trans (epf_disc_first hr₀ hx))
    (s.charge_disc hb ht ht' hv hv₀ H hc hl hr₀ hR₂) (Y.loss_disc hr₀)
    (Z:=epfTripRatio α h ^ n * epfAcc (s.fuel p τ) n)
    (G:=∑ j ∈ range n, epfTripRatio α h ^ j * epfLogScale A v (2*D) j)
    (by simpa only [mul_assoc] using hh₀)
  linarith only [he',mul_le_mul_of_nonneg_left (s.fuel_upper hb ht ht' hv hv₀)
    (pow_nonneg hr₀ n)]

end EPFRelaySum

section EPFRelayRule
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω] {M : ℕ → Ω → β} {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

def epfRelayRule (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (i : ℕ) (A T : ℕ → ℝ)
    (R W P : ℝ) : Prop :=
  ∃ U : ℕ, 1 ≤ U ∧
  ∀ {a K n m : ℕ} {v : ℕ → ℕ} {D : ℝ}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ},
    Monotone v → (∀ j, v j ≤ v n) → a ≤ v 0 → i ≤ v 0 → 0 < v 0 →
    (∀ j < n, epfRelation B T a (v j) (v (j+1))) →
    U*2^(v n) ≤ 2^m → (U:ℝ)*epfLL (v n-a) ≤ K → 0 < D →
    epfInput B p i a K (v 0) (v n) m D A G V →
    W*K ≤ P*(R ^ n * ((v n-a:ℕ):ℝ)) +
      288 * ∑ j ∈ range n, R ^ j * epfLogScale A v (2*D) j

lemma epf_q_dvd_mono {b l u : ℕ} (h : l ≤ u) : epfQ b l ∣ epfQ b u :=
  pow_dvd_pow _ (epfQIdx_mono _ h)

lemma epf_input_story
    (H : epfInput B p i a K (v 0) (v n) m D A G V)
    (hD : 0 < D) (hv : Monotone v) (hv' : ∀ j, v j ≤ v n) (hv₀ : a ≤ v 0)
    {U : ℝ} (hU : 1 ≤ U) (hu : U*epfLL (v n-a) ≤ K)
    (hq : ∀ a t m K : ℕ, a ≤ t → t ≤ m →
      U*epfLL (t-a) ≤ K → Nonempty (epfSeries B m a t K C δ)) (r : ℕ) :
    ∃ Ω : Type, ∃ _ : Fintype Ω, Nonempty (epfStudy Ω B i a K n m r v G V D C δ) := by
  have he (j) : Nonempty (epfSeries B m a (v j) K C δ) :=
    hq _ _ _ _ (hv₀.trans (hv (Nat.zero_le _))) ((hv' j).trans (by have := H.large;omega))
      ((mul_le_mul_of_nonneg_left (epf_ll_mono (Nat.sub_le_sub_right (hv' j) a))
        (zero_le_one.trans hU)).trans hu)
  exact epf_story_of (fun j => (he j).some) (2*r) n hv (by positivity) H.pair

lemma epf_ready_chain
    (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hk : ∀ b ∈ B, 32*(b:ℝ) ≤ k*τ) (hr : k*B.card+2 ≤ r) (hr' : 6 ≤ r)
    (hv : Monotone v) (hv' : ∀ j, v j ≤ v n) (hv₀ : a ≤ v 0) (hi : i ≤ v 0)
    (hT : ∀ j < n, epfRelation B T a (v j) (v (j+1)))
    (hw : epfWidth (epfWidthSum B) (2*r)*2^(v n) ≤ 2^m)
    (hw' : 2*Fintype.card B*(2*2*2^(v n)) ≤ 2^m) (hvM : v n ≤ m)
    (hL : ∀ b : B, epfQ b (v n) ∣ L) :
    (∀ j < n, epfLowData B p τ i a (v j) (v (j+1)) m k r) ∧
    (∀ j < n, epfMomentReady B T a (v j) (v (j+1)) (2^m) L) := by
  have he (j) : (2:ℕ)^(v j) ≤ 2^(v n) := Nat.pow_le_pow_right (by decide) (hv' j)
  constructor
  · intro j hj
    exact ⟨hb,ht,ht',hk,hi.trans (hv (Nat.zero_le _)),hv₀.trans (hv (Nat.zero_le _)),
      hv (Nat.le_succ j),(hv' _).trans hvM,hr,hr',(Nat.mul_le_mul_left _ (he j)).trans hw⟩
  · intro j hj
    exact ⟨fun b => (epf_q_dvd_mono (hv' j)).trans (hL b),hv₀.trans (hv (Nat.zero_le _)),
      hv (Nat.le_succ j),(Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (he (j+1)))).trans hw',
      Nat.pow_le_pow_right (by decide) ((hv' _).trans hvM),hT j hj⟩

end EPFRelayRule

section EPFRelayMake
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω] {M : ℕ → Ω → β} {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

lemma epf_relay_rule {c : ℝ} (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hc : 0 < c) (hl : epfLum B p τ c) (ha : epfMeans A)
    (hα : 3/2 ≤ α) (hα' : α ≤ 2) (hh : 0 < h) (hh' : h ≤ 1)
    (hclock : epfClockCover B) (hledger : epfLedgerRule B p τ α h)
    (T : ℕ → ℝ) (i : ℕ) :
    epfRelayRule B p i A T (epfTripRatio α h) (h*c)
      (864*(B.card * (-Real.log τ))) := by
  let δ := h*c/1000000
  have hd : 0 < δ := by unfold δ;positivity
  have hd' : 1000000 * δ ≤ h*c := by unfold δ;linarith
  obtain ⟨k,hk⟩ := epf_vary_exponent B ht
  let r := k*B.card+6
  obtain ⟨C,E,hC,hE,hq⟩ := epf_series_exists hb hclock hd
  obtain ⟨U,hU,hg⟩ := hledger E δ hE hd
  obtain ⟨W,hW⟩ := exists_nat_gt
    (max C ((epfFixedFee B τ i k r T + 144 * Real.log 2)/δ))
  obtain ⟨hC',hF⟩ := max_le_iff.mp hW.le
  let R := U+W+epfWidth (epfWidthSum B) (2*r)+2*Fintype.card B*(2*2)
  have he : U ≤ R := by unfold R;omega
  have he' : (W:ℝ) ≤ R := Nat.cast_le.mpr (by unfold R;omega)
  refine ⟨R,hU.trans he,?_⟩
  intro a K n m v D G V hv hv' hv₀ hi hp hT hm hu hD H
  have hll : 0 ≤ epfLL (v n-a) := zero_le_one.trans (epf_ll_one _)
  have hwd : (W:ℝ) ≤ K :=
    he'.trans ((le_mul_of_one_le_right (by positivity) (epf_ll_one _)).trans hu)
  obtain ⟨Ω,inst,⟨s⟩⟩ := epf_input_story H hD hv hv' hv₀ hC
    ((mul_le_mul_of_nonneg_right (hC'.trans he') hll).trans hu) hq r
  letI : Fintype Ω := inst
  obtain ⟨L,hL,hM,hgrid⟩ := epf_mesh_exists hb (2^m) (v n) (by positivity)
  letI : NeZero L := ⟨hL.ne'⟩
  obtain ⟨Y⟩ := hg hM s hv hv₀ ((Nat.mul_le_mul_right _ he).trans hm)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) hll).trans hu) hgrid
    (fun ω hω => H.small _ (s.nonzero hω))
  obtain ⟨hlo,hr⟩ := epf_ready_chain hb ht ht' hk
    (r:=r) (by unfold r;omega) (by unfold r;omega) hv hv' hv₀ hi hT
    ((Nat.mul_le_mul_right _ (show epfWidth (epfWidthSum B) (2*r) ≤ R by unfold R;omega)).trans hm)
    (by rw [← Nat.mul_assoc];exact (Nat.mul_le_mul_right _
      (show 2*Fintype.card B*(2*2) ≤ R by unfold R;omega)).trans hm)
    (by have := H.large;omega) hgrid
  exact Y.relay_sum hb ht ht' hc hl ha hα hα' hh hh' hd hd' hD hv hv₀ hp H hlo hr
    (by rw [mul_comm δ];exact (div_le_iff₀ hd).mp (hF.trans hwd))

end EPFRelayMake

section EPFRelayNorm
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω] {M : ℕ → Ω → β} {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

variable {W P : ℝ} {full : Bool}

lemma epf_clip_mono (hv : ∀ j < n, v j < v (j+1)) :
    Monotone (fun j => v (min j n)) := by
  apply monotone_nat_of_le_succ
  intro j
  rcases lt_or_ge j n with hj|hj
  · rw [min_eq_left hj.le,min_eq_left hj]
    exact (hv j hj).le
  · rw [min_eq_right hj,min_eq_right (by omega : n ≤ j+1)]

lemma epf_logscale_nn (ha : epfMeans A) (hj : j ≤ v 0)
    (hv : Monotone v) (hg : 0 < epfGain A full a j) (l : ℕ) :
    0 ≤ epfLogScale A v (epfGain A full a j) l :=
  Real.log_nonneg ((one_le_div hg).mpr ((epf_gain_le ha full a j).trans
    (epf_max_ge A (hj.trans (hv (Nat.zero_le _))))))

lemma epf_relay_to_chain
    (hb : epfModel B p) (ha : epfMeans A) (htr : epfTrials B p i A)
    (hr : 0 < R) (hw : 0 < W) (h : epfRelayRule B p i A T R W P) :
    ∃ C : ℝ, 1 ≤ C ∧ epfChain B i A (epfRelation B T) R C := by
  obtain ⟨U,hU,hg⟩ := h
  obtain ⟨C,h₁,h₂⟩ := exists_ge_ge (max 216 (U:ℝ)) (max (P/W) (288/W))
  obtain ⟨hc,hu⟩ := max_le_iff.mp h₁
  obtain ⟨hp,hq⟩ := max_le_iff.mp h₂
  refine ⟨C,by linarith,?_⟩
  intro a j s K n v full hj hs hK hv hi hf hinc hT hc' hign hD
  let w (l) := v (min l n)
  have he (l) (hl : l ≤ n) : w l = v l := congrArg v (min_eq_left hl)
  have h₀ := he 0 (Nat.zero_le n)
  have hn := he n le_rfl
  have hw' : Monotone w := epf_clip_mono hinc
  have hm (l) : w l ≤ w n := by
    change v (min l n) ≤ w n
    rw [← he _ (min_le_right l n)]
    exact hw' (min_le_right _ _)
  have hn' (l) := epf_logscale_nn ha (show j ≤ w 0 by omega) hw' hD l
  let G := fun l => R^l * epfLogScale A w (epfGain A full a j) l
  have hG (l) : 0 ≤ G l := mul_nonneg (pow_nonneg hr.le _) (hn' _)
  have hs₀ : 0 ≤ ∑ l ∈ range n, G l := sum_nonneg fun l _ => hG _
  have hu' : U*epfLL (w n-a) ≤ (K:ℝ) := by
    rw [hn]
    exact (mul_le_mul_of_nonneg_right hu (zero_le_one.trans (epf_ll_one _))).trans hc'
  have hcK : (216:ℝ) ≤ K :=
    hc.trans ((le_mul_of_one_le_right (by linarith) (epf_ll_one _)).trans hc')
  have hcKn : 216 ≤ K := by exact_mod_cast hcK
  suffices hh : (K:ℝ) ≤ C*(R^n*((w n-a:ℕ):ℝ) + ∑ l ∈ range n, G l) by
    rw [hn] at hh
    have hg' : (∑ l ∈ range n, G l) =
        ∑ l ∈ range n, R^l * Real.log (epfMax A (v (l+1))/epfGain A full a j) := by
      exact sum_congr rfl fun l hl => by unfold G epfLogScale;rw [he _ (mem_range.mp hl)]
    rw [hg'] at hh
    exact hh
  have hX : 0 ≤ R^n*((w n-a:ℕ):ℝ) := by positivity
  by_cases hcut : 2^108 * ((2:ℝ)^j / 2^s) * epfMax A s ≤ epfGain A full a j
  · obtain ⟨m,hM,Z,V,H⟩ := epf_start hb ha htr hj hs (show s ≤ w 0 by omega)
      (show i ≤ w 0 by omega) (hw' (Nat.zero_le n)) hf (by rw [h₀];exact hign) hD hcut
      (U*2^(w n))
    have hcomp (l) (hl : l < n) : epfRelation B T a (w l) (w (l+1)) := by
      rw [he l hl.le,he _ hl]
      exact hT l hl
    have hh := hg hw' hm (show a ≤ w 0 by omega) (show i ≤ w 0 by omega)
      (by omega) hcomp (hM.trans_lt Nat.lt_two_pow_self).le hu'
      (div_pos hD zero_lt_two) H
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
    change W*K ≤ P*(R^n*((w n-a:ℕ):ℝ)) + 288*(∑ l ∈ range n, G l) at hh
    exact (mul_le_mul_iff_right₀ hw).mp (by
      linarith only [hh,mul_le_mul_of_nonneg_right ((div_le_iff₀ hw).mp hp) hX,
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hw).mp hq) hs₀])
  · cases n with
    | zero =>
      rw [pow_zero,mul_comm (1:ℝ),mul_one]
      have hks : (K:ℝ) ≤ ((w 0-a:ℕ):ℝ) := by exact_mod_cast (show K ≤ w 0-a by omega)
      exact hks.trans ((le_add_of_nonneg_right hs₀).trans (le_mul_of_one_le_left
        (add_nonneg (by positivity) hs₀) (by linarith)))
    | succ n =>
      have hearly := epf_early_log ha (show s ≤ w (0+1) by
        exact (show s ≤ w 0 by omega).trans (hw' (Nat.zero_le _)))
        hD hK hcKn (le_of_not_ge hcut)
      have hi' : G 0 ≤ ∑ l ∈ range (n+1), G l :=
        single_le_sum (f:=G) (fun l _ => hG l) (mem_range.mpr (by omega))
      unfold G epfLogScale at hi'
      rw [pow_zero,one_mul] at hi'
      have hl' : (K:ℝ) ≤ 4 * (R^(n+1)*((w (n+1)-a:ℕ):ℝ) + ∑ l ∈ range (n+1), G l) := by
        unfold G epfLogScale
        linarith only [hearly,hi',hX]
      exact hl'.trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hX hs₀))

end EPFRelayNorm

section EPFTripLedger
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω] {M : ℕ → Ω → β} {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

lemma epf_trip_of_ledger
    (hb : epfModel B p) (ha : epfMeans A) (ht : epfTrials B p i A)
    (hs : epfTriple B p d τ) (hc : epfClockCover B)
    (hh : 0 < h) (hh' : h ≤ 1) (hl : epfLedgerRule B p τ (epfAlpha d) h) :
    epfTripChain B i A d := by
  obtain ⟨c,hc',hL⟩ := epf_price_lower hb hs.floor_pos hs.floor_lt
  have hα : 3/2 ≤ epfAlpha d := by unfold epfAlpha;split <;> norm_num
  have hα' : epfAlpha d ≤ 2 := by unfold epfAlpha;split <;> norm_num
  obtain ⟨_,_,hR,_,hR',_⟩ := epf_ratio_data hα hα' hh hh'
  have he : epfAlpha d/(epfAlpha d+1) = if d = 6 then 3/5 else 2/3 := by
    unfold epfAlpha
    split <;> norm_num
  have hr : 0 < epfTripRatio (epfAlpha d) h := by linarith
  refine ⟨_,hr,hR'.trans_eq he,fun T => ?_⟩
  exact epf_relay_to_chain hb ha ht hr (mul_pos hh hc')
    (epf_relay_rule hb hs.floor_pos hs.floor_lt.le hc' hL ha hα hα' hh hh' hc hl T i)

end EPFTripLedger
section EPFCarry
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {D E H J K R S T τ α h : ℝ} {c : epfR → ℕ}
    {W : Finset ℕ} {X X' : ℝ → Prop} {P P' : epfG m → Prop}
    {f f' : epfSigned (epfDeck B L)} {g g' : epfSigned (epfTray B L)}
    {A A' : epLaw (epfVec (epfLiftCoord B) (2^m))}

def epfFuture (W : Finset ℕ) (u N : ℕ) (A : epLaw (epfVec (epfLiftCoord B) (2^m))) :=
  ∀ t, A.vhat t ≠ 0 → ∀ e : epfR × epfR, epfSupport B u N (epfAngle (t (.inl e))) ⊆ W

def epfCarry (W : Finset ℕ) (u v N : ℕ) (A : epLaw (epfVec (epfLiftCoord B) (2^m)))
    (K : ℝ) :=
  ∀ q : epLaw (epfVec (epfLiftCoord B) (2^m)), epfFuture W v N q →
    epfFuture W u N (A.mix q) ∧ ∀ D : ℝ, epfBox q (2^v) D →
      epfBox (A.mix q) (2^u) (Real.exp (K-180*epgWidth u v)*D)

lemma epf_width_nn (u v : ℕ) : 0 ≤ epgWidth u v :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)

lemma epf_width_add (hu : u ≤ v) (hv : v ≤ w) :
    epgWidth u w = epgWidth u v + epgWidth v w := by
  rw [epgWidth,epgWidth,epgWidth,← add_mul,← Nat.cast_add]
  congr 2
  omega

lemma epfCarry.mix (ha : epfCarry W u v N A D) (hb : epfCarry W v w N A' E)
    (hu : u ≤ v) (hv : v ≤ w) : epfCarry W u w N (A.mix A') (D+E) := by
  intro q hq
  rw [epLaw.mix_assoc]
  obtain ⟨hb₁,hb₂⟩ := hb q hq
  obtain ⟨ha₁,ha₂⟩ := ha _ hb₁
  refine ⟨ha₁,fun C hc => ?_⟩
  have he : D + E - 180 * epgWidth u w =
      D - 180 * epgWidth u v + (E - 180 * epgWidth v w) := by
    rw [epf_width_add hu hv];ring
  rw [he,Real.exp_add,mul_assoc]
  exact ha₂ _ (hb₂ _ hc)

lemma epf_box_nn {U : ℝ} (ha : epfBox A U D) : 0 ≤ D :=
  le_trans (sum_nonneg fun x _ => mul_nonneg (A.nn x) (by split <;> simp)) (ha 0)

lemma epfCarry.mono (ha : epfCarry W u v N A D) (h : D ≤ E) : epfCarry W u v N A E := by
  intro q hq
  obtain ⟨hh,h'⟩ := ha q hq
  exact ⟨hh,fun C hc => (h' _ hc).mono (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (sub_le_sub_right h _)) (epf_box_nn hc))⟩

lemma epfSigned.mix_nonzero {G : Type} [Fintype G] [AddCommGroup G]
    {f g : epfSigned G} {z : G} (h : (f.mix g).w z ≠ 0) :
    ∃ x y, f.w x ≠ 0 ∧ g.w y ≠ 0 ∧ z=x+y := by
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hx
  exact ⟨x,z-x,h₁,h₂,by abel⟩

def epfChannel (hm : 2^m ∣ L) (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (P : epfG m → Prop)
    (u v N : ℕ) (f : epfSigned (epfDeck B L)) : Prop :=
  epfLiftDom f 6 (2^N) ∧ (∀ x, f.w x ≠ 0 → epfMesh B u x) ∧
  ∀ t, P t → epfPattern hm f t = epfPoly B p u v t

lemma epfChannel.mix (hb : epfModel B p)
    (hf : epfChannel hm B p P u v N f) (hg : epfChannel hm B p P v w N f')
    (hu : u ≤ v) (hv : v ≤ w) : epfChannel hm B p P u w N (f.mix f') := by
  refine ⟨epfLiftDom.mix (by positivity) hf.1 hg.1,?_,?_⟩
  · intro x hx
    obtain ⟨y,z,hy,hz,rfl⟩ := epfSigned.mix_nonzero hx
    exact (hf.2.1 _ hy).add ((hg.2.1 _ hz).mono hu)
  · intro t ht
    rw [epf_pattern_mix,hf.2.2 _ ht,hg.2.2 _ ht,epf_poly_split hb hu hv]

lemma epfMaskData.mix (hg : epfMaskData g u N) (hg' : epfMaskData g' v N) (hu : u ≤ v) :
    epfMaskData (g.mix g') u N := by
  refine ⟨epfLiftDom.mix (by positivity) hg.1 hg'.1,?_⟩
  intro x hx
  obtain ⟨y,z,hy,hz,rfl⟩ := epfSigned.mix_nonzero hx
  exact (hg.2 _ hy).add ((hg'.2 _ hz).mono hu)

end EPFCarry

section EPFPaint
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {D E H J K R S T τ α h : ℝ} {c : epfR → ℕ}
    {W : Finset ℕ} {X X' : ℝ → Prop} {P P' : epfG m → Prop}
    {f f' : epfSigned (epfDeck B L)} {g g' : epfSigned (epfTray B L)}
    {A A' : epLaw (epfVec (epfLiftCoord B) (2^m))}

noncomputable def epfShade (hm : 2^m ∣ L) (g : epfSigned (epfTray B L))
    (t : epfVec epfR (2^m)) : ℝ := (epfMaskPattern hm g t).re

def epfPaint (hm : 2^m ∣ L) (g : epfSigned (epfTray B L)) : Prop :=
  ∀ t, epfMaskPattern hm g t = epfShade hm g t ∧ 0 ≤ epfShade hm g t

lemma epfPaint.mk (F : epfVec epfR (2^m) → ℝ)
    (he : ∀ t, epfMaskPattern hm g t = F t) (hn : ∀ t, 0 ≤ F t) : epfPaint hm g := by
  intro t
  rw [epfShade,he,Complex.ofReal_re]
  exact ⟨rfl,hn t⟩

lemma epfPaint.shade (hg : epfPaint hm g) (hg' : epfPaint hm g') (t : epfVec epfR (2^m)) :
    epfShade hm (g.mix g') t = epfShade hm g t * epfShade hm g' t := by
  rw [epfShade,epf_mask_pattern_mix,(hg t).1,(hg' t).1,← Complex.ofReal_mul,
    Complex.ofReal_re]

lemma epfPaint.mix (hg : epfPaint hm g) (hg' : epfPaint hm g') : epfPaint hm (g.mix g') := by
  intro t
  rw [hg.shade hg',epf_mask_pattern_mix,(hg t).1,(hg' t).1,Complex.ofReal_mul]
  exact ⟨rfl,mul_nonneg (hg t).2 (hg' t).2⟩

def epfCloseAll (N : ℕ) (y : epfR → ℝ) (t : epfVec epfR (2^m)) :=
  ∀ i, |epfAngle (t i)-y i| * 2^N ≤ 1

def epfAccept (hm : 2^m ∣ L) (N : ℕ) (g : epfSigned (epfTray B L)) (y : epfR → ℝ) : Prop :=
  ∀ t, epfCloseAll N y t → 1 ≤ epfShade hm g t

lemma epfAccept.mix {y : epfR → ℝ} (hg : epfPaint hm g) (hg' : epfPaint hm g')
    (h : epfAccept hm N g y) (h' : epfAccept hm N g' y) :
    epfAccept hm N (g.mix g') y := by
  intro t ht
  rw [hg.shade hg']
  exact one_le_mul_of_one_le_of_one_le (h _ ht) (h' _ ht)

noncomputable def epfFloorTag (u : ℕ) (x : ℝ) := ⌊(2:ℝ)^u*x⌋
noncomputable def epfSTag (c : epfR → ℕ) (u : ℕ) (y : epfR → ℝ) :=
  epfFloorTag u (epgScalar c y)

def epfAll (X : ℝ → Prop) (y : epfR → ℝ) : Prop := ∀ j, X (y j)

def epfQuota {Y : Type} (f : ℕ → Y → ℤ) (X : Y → Prop) (u v : ℕ) (H : ℝ) : Prop :=
  ∀ z, ∃ I : Finset ℤ, (I.card:ℝ) ≤ Real.exp H ∧ ∀ x, X x → f u x = z → f v x ∈ I

lemma epf_union_count {Y Z : Type} [DecidableEq Z] {I : Finset Y} {f : Y → Finset Z}
    (hi : (I.card:ℝ) ≤ Real.exp H) (h : ∀ x ∈ I, ((f x).card:ℝ) ≤ Real.exp J) :
    ((I.biUnion f).card:ℝ) ≤ Real.exp (H+J) := by
  refine (Nat.cast_le.mpr (card_biUnion_le : (I.biUnion f).card ≤ ∑ x ∈ I, (f x).card)).trans ?_
  rw [Nat.cast_sum,Real.exp_add]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le

lemma epfQuota.join {Y : Type} {f : ℕ → Y → ℤ} {X : Y → Prop}
    (h : epfQuota f X u v H) (h' : epfQuota f X v w J) :
    epfQuota f X u w (H+J) := by
  intro z
  obtain ⟨I,hI,hx⟩ := h z
  choose S hs ht using h'
  exact ⟨I.biUnion S,epf_union_count hI (fun i _ => hs i),fun x h₁ h₂ =>
    mem_biUnion.mpr ⟨f v x,hx x h₁ h₂,ht _ x h₁ rfl⟩⟩

lemma epfQuota.mono {Y : Type} {f : ℕ → Y → ℤ} {X X' : Y → Prop}
    (h : epfQuota f X u v H) (hx : ∀ x, X' x → X x) (hh : H ≤ J) :
    epfQuota f X' u v J := by
  intro z
  obtain ⟨I,hI,hi⟩ := h z
  exact ⟨I,hI.trans (Real.exp_le_exp.mpr hh),fun x h => hi x (hx _ h)⟩

end EPFPaint

section EPFOffer
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {D E H J K R S T τ α h : ℝ} {c : epfR → ℕ}
    {W : Finset ℕ} {X X' : ℝ → Prop} {P P' : epfG m → Prop}
    {f f' : epfSigned (epfDeck B L)} {g g' : epfSigned (epfTray B L)}
    {A A' : epLaw (epfVec (epfLiftCoord B) (2^m))}

def epfIssue (hm : 2^m ∣ L) (W : Finset ℕ) (u v N : ℕ)
    (f : epfSigned (epfDeck B L)) (g : epfSigned (epfTray B L)) (K : ℝ) :=
  epfMaskData g u N ∧ epfPaint hm g ∧ epfCarry W u v N (epfLiftLaw hm f.p g.p) K

lemma epfIssue.mix (hg : epfIssue hm W u v N f g D)
    (hg' : epfIssue hm W v w N f' g' E) (hu : u ≤ v) (hv : v ≤ w) :
    epfIssue hm W u w N (f.mix f') (g.mix g') (D+E) := by
  refine ⟨hg.1.mix hg'.1 hu,hg.2.1.mix hg'.2.1,?_⟩
  change epfCarry W u w N (epfLiftLaw hm (f.p.mix f'.p) (g.p.mix g'.p)) (D+E)
  rw [epf_lift_mix]
  exact hg.2.2.mix hg'.2.2 hu hv

abbrev epfOfferTag (B : Finset ℕ) (L : ℕ) [NeZero L] := ℤ × epfSigned (epfTray B L)

def epfOffer (hm : 2^m ∣ L) (W : Finset ℕ) (c : epfR → ℕ)
    (X : ℝ → Prop) (u v N : ℕ) (f : epfSigned (epfDeck B L)) (H K : ℝ) : Prop :=
  ∀ z, ∃ I : Finset (epfOfferTag B L), (I.card:ℝ) ≤ Real.exp H ∧
    (∀ i ∈ I, epfIssue hm W u v N f i.2 K) ∧
    ∀ y, epfAll X y → epfSTag c u y = z → ∃ i ∈ I,
      epfSTag c v y = i.1 ∧ epfAccept hm N i.2 y

lemma epfOffer.mono (hg : epfOffer hm W c X u v N f H K)
    (hx : ∀ x, X' x → X x) (hh : H ≤ J) (hk : K ≤ D) :
    epfOffer hm W c X' u v N f J D := by
  intro z
  obtain ⟨I,hI,hi,hy⟩ := hg z
  exact ⟨I,hI.trans (Real.exp_le_exp.mpr hh),fun i h =>
    ⟨(hi _ h).1,(hi _ h).2.1,(hi _ h).2.2.mono hk⟩,
    fun y h => hy y (fun j => hx _ (h j))⟩

noncomputable def epfMergeSlip (i j : epfOfferTag B L) : epfOfferTag B L := (j.1,i.2.mix j.2)

lemma epfOffer.join (hg : epfOffer hm W c X u v N f H D)
    (hg' : epfOffer hm W c X v w N f' J E) (hu : u ≤ v) (hv : v ≤ w) :
    epfOffer hm W c X u w N (f.mix f') (H+J) (D+E) := by
  intro z
  obtain ⟨I,hI,hi,hy⟩ := hg z
  choose S hs ht hz using hg'
  let Q (i : epfOfferTag B L) := (S i.1).image (epfMergeSlip i)
  refine ⟨I.biUnion Q,epf_union_count hI (fun i _ =>
    (Nat.cast_le.mpr card_image_le).trans (hs _)),?_,?_⟩
  · intro j hj
    obtain ⟨i,hi',hj'⟩ := mem_biUnion.mp hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj'
    exact (hi i hi').mix (ht _ _ hk) hu hv
  · intro y h h'
    obtain ⟨i,hi',he,ha⟩ := hy y h h'
    obtain ⟨j,hj,hj',hb⟩ := hz _ y h he
    exact ⟨epfMergeSlip i j,mem_biUnion.mpr ⟨i,hi',mem_image_of_mem _ hj⟩,
      hj',epfAccept.mix (hi i hi').2.1 (ht _ _ hj).2.1 ha hb⟩

end EPFOffer

section EPFPatch
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {D E H J K R S T τ α h : ℝ} {c : epfR → ℕ}
    {W : Finset ℕ} {X X' : ℝ → Prop} {P P' : epfG m → Prop}
    {f f' : epfSigned (epfDeck B L)} {g g' : epfSigned (epfTray B L)}
    {A A' : epLaw (epfVec (epfLiftCoord B) (2^m))}

def epfJointPatch (hm : 2^m ∣ L) (B : Finset ℕ) (p : ℕ → ℕ → ℝ)
    (W : Finset ℕ) (c : epfR → ℕ) (X : ℝ → Prop) (P : epfG m → Prop)
    (u v N : ℕ) (H J K : ℝ) : Prop :=
  epfQuota epfCell X u v H ∧ epfQuota (epfSTag c) (epfAll X) u v J ∧
  ∃ (f : epfSigned (epfDeck B L)) (D E : ℝ), D+E ≤ K ∧
    epfChannel hm B p P u v N f ∧ epfOffer hm W c X u v N f D E

lemma epfJointPatch.mono (hq : epfJointPatch hm B p W c X P u v N H J K)
    (hx : ∀ x, X' x → X x) (hp : ∀ t, P' t → P t)
    (hh : H ≤ R) (hj : J ≤ S) (hk : K ≤ T) :
    epfJointPatch hm B p W c X' P' u v N R S T := by
  obtain ⟨hl,hs,f,D,E,hk',hf,hg⟩ := hq
  exact ⟨hl.mono hx hh,hs.mono (fun y h j => hx _ (h j)) hj,f,D,E,hk'.trans hk,
    ⟨hf.1,hf.2.1,fun t ht => hf.2.2 _ (hp t ht)⟩,hg.mono hx le_rfl le_rfl⟩

lemma epfJointPatch.join (hb : epfModel B p)
    (hq : epfJointPatch hm B p W c X P u v N H J K)
    (hq' : epfJointPatch hm B p W c X P v w N R S T)
    (hu : u ≤ v) (hv : v ≤ w) :
    epfJointPatch hm B p W c X P u w N (H+R) (J+S) (K+T) := by
  obtain ⟨hl,hs,f,D,E,hk,hf,hg⟩ := hq
  obtain ⟨hl',hs',f',D',E',hk',hf',hg'⟩ := hq'
  exact ⟨hl.join hl',hs.join hs',f.mix f',D+D',E+E',by linarith,
    hf.mix hb hf' hu hv,hg.join hg' hu hv⟩

def epfFit (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ α h : ℝ) (X : ℝ → Prop)
    (u v : ℕ) (H J K E : ℝ) : Prop :=
  0 ≤ H ∧ 0 ≤ J ∧ 0 ≤ E ∧
  ∀ x, X x →
    2*h*epfPrice B p τ u v x ≤ 144*epfPrice B p τ u v x - 132*H - J + E ∧
    K + (132*α-12)*H + α*J ≤ (144*α-2*h)*epfPrice B p τ u v x + E

lemma epfFit.join {E' : ℝ} (hb : epfModel B p)
    (hq : epfFit B p τ α h X u v H J K E)
    (hq' : epfFit B p τ α h X v w R S T E')
    (hu : u ≤ v) (hv : v ≤ w) :
    epfFit B p τ α h X u w (H+R) (J+S) (K+T) (E+E') := by
  refine ⟨add_nonneg hq.1 hq'.1,add_nonneg hq.2.1 hq'.2.1,
    (add_nonneg) hq.2.2.1 hq'.2.2.1,?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := hq.2.2.2 x hx
  obtain ⟨h₃,h₄⟩ := hq'.2.2.2 x hx
  rw [epf_price_add hb hu hv]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

lemma epfFit.mono (hq : epfFit B p τ α h X u v H J K E)
    (hx : ∀ x, X' x → X x) (he : E ≤ D) :
    epfFit B p τ α h X' u v H J K D := by
  refine ⟨hq.1,hq.2.1,hq.2.2.1.trans he,fun x h => ?_⟩
  obtain ⟨h₁,h₂⟩ := hq.2.2.2 x (hx _ h)
  exact ⟨h₁.trans (add_le_add_right he _),h₂.trans (add_le_add_right he _)⟩

end EPFPatch

section EPFNeutral
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {D E H J K R S T τ α h : ℝ} {c : epfR → ℕ}
    {W : Finset ℕ} {X X' : ℝ → Prop} {P P' : epfG m → Prop}
    {f f' : epfSigned (epfDeck B L)} {g g' : epfSigned (epfTray B L)}
    {A A' : epLaw (epfVec (epfLiftCoord B) (2^m))}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [Fintype G] [AddCommGroup G]

noncomputable def epfNeutral (G : Type) [Fintype G] [AddCommGroup G] :=
  epfSigned.positive (epfPure (0:G))

lemma epf_neutral_val (F : G → ℂ) : (epfNeutral G).val F = F 0 := by
  simp [epfNeutral,epfSigned.positive,epfSigned.val,epfPure,apply_ite Complex.ofReal]

lemma epf_neutral_nz {x : G} (h : (epfNeutral G).w x ≠ 0) : x = 0 := by
  by_contra hn
  exact h (by simp [epfNeutral,epfSigned.positive,epfPure,hn])

lemma epf_neutral_dom (r : ℕ) (U : ℝ) :
    epfLiftDom (epfNeutral (epfVec ι L)) r U := by
  intro x
  by_cases hx : x = 0
  · subst x
    simp [epfNeutral,epfSigned.positive,epfPure,epfVecWt,epf_wt_zero]
  · simp [epfNeutral,epfSigned.positive,epfPure,hx]

lemma epf_pure_tuple :
    (epLaw.tuple fun _ : ι => epfPure (0:G)) = epfPure 0 := by
  apply epLaw.ext_E
  intro F
  unfold epLaw.E
  apply sum_congr rfl
  intro x _
  congr 1
  by_cases hx : x = 0
  · subst x
    simp [epLaw.tuple,epfPure]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    simp only [Pi.zero_apply] at hi
    rw [show (epfPure 0).w x = 0 by simp [epfPure,hx]]
    exact prod_eq_zero (mem_univ i) (by simp [epfPure,hi])

lemma epf_pure_lift (hm : 2^m ∣ L) :
    epfLiftLaw hm (epfPure (0:epfDeck B L)) (epfPure 0) = epfPure 0 := by
  apply epLaw.ext_E
  intro F
  rw [epfLiftLaw,epLaw.push_E,epfBatch,epf_pure_tuple,epLaw.E_prod,epfPure_E,
    epfPure_E,epfPure_E]
  congr 1
  have he := epf_projection_add hm (0 : epfColumns B L) 0
  rw [zero_add] at he
  have he' : epfProjection hm (0:epfColumns B L) = 0 :=
    (add_left_cancel) (he.symm.trans (add_zero _).symm)
  exact he'

lemma epf_pure_carry : epfCarry W u u N (epfPure (0:epfVec (epfLiftCoord B) (2^m))) 0 := by
  intro q hq
  rw [epfPure_mix]
  simp only [epgWidth,Nat.sub_self,Nat.cast_zero,zero_mul,mul_zero,sub_zero,
    Real.exp_zero,one_mul]
  exact ⟨hq,fun _ h => h⟩

lemma epf_zero_channel :
    epfChannel hm B p P u u N (epfNeutral (epfDeck B L)) := by
  refine ⟨epf_neutral_dom _ _,?_,?_⟩
  · intro x hx b
    rw [epf_neutral_nz hx,Pi.zero_apply]
    exact dvd_zero _
  · intro t _
    rw [epfPattern,epf_neutral_val,epfPoly,epf_place_empty B le_rfl]
    simp [epfTotal]

lemma epf_zero_paint (hm : 2^m ∣ L) (t : epfVec epfR (2^m)) :
    epfMaskPattern hm (epfNeutral (epfTray B L)) t = 1 := by
  rw [epfMaskPattern,epf_neutral_val]
  simp [epfWaveRow,epfRowVec,epfTotal]

end EPFNeutral

section EPFClosed
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {D E H J K R S T τ α h : ℝ} {c : epfR → ℕ}
    {W : Finset ℕ} {X X' : ℝ → Prop} {P P' : epfG m → Prop}
    {f f' : epfSigned (epfDeck B L)} {g g' : epfSigned (epfTray B L)}
    {A A' : epLaw (epfVec (epfLiftCoord B) (2^m))}

lemma epfQuota.same {Y : Type} (f : ℕ → Y → ℤ) (X : Y → Prop) (u : ℕ) :
    epfQuota f X u u 0 := fun z => ⟨{z},by simp,fun _ _ h => mem_singleton.mpr h⟩

lemma epfJointPatch.same : epfJointPatch hm B p W c X P u u N 0 0 0 := by
  refine ⟨epfQuota.same _ _ _,epfQuota.same _ _ _,epfNeutral _,0,0,by norm_num,
    epf_zero_channel,fun z => ?_⟩
  let g := epfNeutral (epfTray B L)
  have he (t : epfVec epfR (2^m)) : epfMaskPattern hm g t = 1 := epf_zero_paint _ _
  refine ⟨{(z,g)},by simp,?_,fun y _ h => ⟨(z,g),mem_singleton_self _,h,?_⟩⟩
  · intro j hj
    obtain rfl := mem_singleton.mp hj
    refine ⟨⟨epf_neutral_dom _ _,?_⟩,epfPaint.mk (fun _ => 1)
      (fun t => by simpa using he t) (fun _ => zero_le_one),?_⟩
    · intro x hx i b
      rw [epf_neutral_nz hx]
      exact dvd_zero _
    · change epfCarry W u u N (epfLiftLaw hm (epfPure (0:epfDeck B L)) (epfPure 0)) 0
      rw [epf_pure_lift]
      exact epf_pure_carry
  · intro t _
    change 1 ≤ (epfMaskPattern hm g t).re
    rw [he,Complex.one_re]

lemma epfFit.same : epfFit B p τ α h X u u 0 0 0 0 := by
  refine ⟨le_rfl,le_rfl,le_rfl,fun x _ => ?_⟩
  simp [epfPrice,epf_place_empty B (le_refl u)]

def epfClosed (hm : 2^m ∣ L) (B : Finset ℕ) (p : ℕ → ℕ → ℝ)
    (τ α h : ℝ) (W : Finset ℕ) (c : epfR → ℕ) (X : ℝ → Prop)
    (P : epfG m → Prop) (u v N : ℕ) (E : ℝ) : Prop :=
  ∃ H J K : ℝ, epfJointPatch hm B p W c X P u v N H J K ∧ epfFit B p τ α h X u v H J K E

lemma epfClosed.same : epfClosed hm B p τ α h W c X P u u N 0 :=
  ⟨0,0,0,epfJointPatch.same,epfFit.same⟩

lemma epfClosed.mono (hq : epfClosed hm B p τ α h W c X P u v N E)
    (hx : ∀ x, X' x → X x) (hp : ∀ t, P' t → P t) (he : E ≤ D) :
    epfClosed hm B p τ α h W c X' P' u v N D := by
  obtain ⟨H,J,K,h₁,h₂⟩ := hq
  exact ⟨H,J,K,h₁.mono hx hp le_rfl le_rfl le_rfl,h₂.mono hx he⟩

lemma epfClosed.join (hb : epfModel B p)
    (hq : epfClosed hm B p τ α h W c X P u v N D)
    (hq' : epfClosed hm B p τ α h W c X P v w N E) (hu : u ≤ v) (hv : v ≤ w) :
    epfClosed hm B p τ α h W c X P u w N (D+E) := by
  obtain ⟨H,J,K,h₁,h₂⟩ := hq
  obtain ⟨R,S,T,h₃,h₄⟩ := hq'
  exact ⟨_,_,_,h₁.join hb h₃ hu hv,h₂.join hb h₄ hu hv⟩

lemma epfClosed.chain {n : ℕ} {a : ℕ → ℕ} {e : ℕ → ℝ}
    (hb : epfModel B p) (ha : Monotone a)
    (hQ : ∀ j < n, epfClosed hm B p τ α h W c X P (a j) (a (j+1)) N (e j)) :
    epfClosed hm B p τ α h W c X P (a 0) (a n) N (∑ j ∈ range n, e j) := by
  induction n with
  | zero => rw [range_zero,sum_empty];exact epfClosed.same
  | succ n ih =>
    rw [sum_range_succ]
    exact (ih (fun j hj => hQ j (by omega))).join hb (hQ n (by omega))
      (ha (Nat.zero_le _)) (ha (Nat.le_succ _))

lemma epfCarry.finish (ha : epfCarry W u N N A K) :
    epfBox A (2^u) (Real.exp (K-180*epgWidth u N)) := by
  have hh : epfFuture W N N (epfPure (0:epfVec (epfLiftCoord B) (2^m))) := by
    intro t ht e
    simp [epfSupport]
  have hq : epfBox (epfPure (0:epfVec (epfLiftCoord B) (2^m))) (2^N) 1 := by
    intro z
    rw [epfPure_E]
    split <;> simp
  have hp := (ha _ hh).2 1 hq
  rw [epLaw.mix_comm,epfPure_mix,mul_one] at hp
  exact hp

end EPFClosed

section EPFPool
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {D E H J K R S T τ α h : ℝ} {c : epfR → ℕ}
    {W : Finset ℕ} {X X' : ℝ → Prop} {P P' : epfG m → Prop}
    {f f' : epfSigned (epfDeck B L)} {g g' : epfSigned (epfTray B L)}
    {A A' : epLaw (epfVec (epfLiftCoord B) (2^m))}

variable {ι Y : Type} [Fintype Y] {I : Finset ι}
    {d : ι → epfSigned (epfTray B L)}

noncomputable def epLaw.epfPool (I : Finset ι) (d : ι → epLaw Y) : epLaw Y :=
  ⟨fun x => ∑ i ∈ I, (d i).w x,fun x => sum_nonneg fun i _ => (d i).nn x⟩

noncomputable def epfSigned.pool (I : Finset ι) (d : ι → epfSigned Y) : epfSigned Y :=
  ⟨fun x => ∑ i ∈ I, (d i).w x,epLaw.epfPool I fun i => (d i).p⟩

lemma epLaw.epfPool_E (I : Finset ι) (d : ι → epLaw Y) (F : Y → ℝ) :
    (epLaw.epfPool I d).E F = ∑ i ∈ I, (d i).E F := by
  simp only [epLaw.epfPool,epLaw.E,sum_mul]
  exact sum_comm

lemma epfSigned.pool_val (I : Finset ι) (d : ι → epfSigned Y) (F : Y → ℂ) :
    (epfSigned.pool I d).val F = ∑ i ∈ I, (d i).val F := by
  simp only [epfSigned.pool,epfSigned.val,sum_mul]
  exact sum_comm

lemma epfMaskData.pool (hg : ∀ i ∈ I, epfMaskData (d i) u N) :
    epfMaskData (epfSigned.pool I d) u N := by
  constructor
  · intro x
    change ‖∑ i ∈ I, (d i).w x‖ * epfVecWt (2^N) x^2 ≤ ∑ i ∈ I, (d i).p.w x
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (sq_nonneg _)).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun i hi => (hg i hi).1 x
  · intro x hx
    obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero hx
    exact (hg i hi).2 _ he

lemma epf_lift_pool (hm : 2^m ∣ L) (p : epLaw (epfDeck B L))
    (I : Finset ι) (q : ι → epLaw (epfTray B L)) (F : epfVec (epfLiftCoord B) (2^m) → ℝ) :
    (epfLiftLaw hm p (epLaw.epfPool I q)).E F =
      ∑ i ∈ I, (epfLiftLaw hm p (q i)).E F := by
  simp only [epfLiftLaw,epLaw.push_E,epfBatch,epLaw.E_prod',epLaw.epfPool_E]

lemma epf_pooled_box (hi : (I.card:ℝ) ≤ Real.exp H)
    (hg : ∀ i ∈ I, epfIssue hm W u N N f (d i) K) :
    epfBox (epfLiftLaw hm f.p (epfSigned.pool I d).p) (2^u)
      (Real.exp (H+K-180*epgWidth u N)) := by
  intro z
  change (epfLiftLaw hm f.p (epLaw.epfPool I fun i => (d i).p)).E _ ≤ _
  rw [epf_lift_pool]
  refine (sum_le_sum (fun i h => (hg i h).2.2.finish z)).trans ?_
  rw [sum_const,nsmul_eq_mul,add_sub_assoc,Real.exp_add]
  exact mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le

lemma epf_pool_positive (hg : ∀ i ∈ I, epfPaint hm (d i)) (t : epfVec epfR (2^m)) :
    epfMaskPattern hm (epfSigned.pool I d) t = ((∑ i ∈ I, epfShade hm (d i) t : ℝ):ℂ) := by
  rw [epfMaskPattern,epfSigned.pool_val,Complex.ofReal_sum]
  exact sum_congr rfl fun i h => (hg i h t).1

lemma epf_pool_physical (hf : epfChannel hm B p P u N N f)
    (hi : (I.card:ℝ) ≤ Real.exp H) (hg : ∀ i ∈ I, epfIssue hm W u N N f (d i) K)
    (hx : ∀ y, epfAll X y → ∃ i ∈ I, epfAccept hm N (d i) y) :
    epfPhysical hm B p u N X P (H+K-180*epgWidth u N) := by
  have hn (i) (hi : i ∈ I) := (hg i hi).2.1
  refine ⟨f,epfSigned.pool I d,(fun t => ∑ i ∈ I, epfShade hm (d i) t),
    hf.1,hf.2.1,hf.2.2,epfMaskData.pool (fun i h => (hg i h).1),epf_pooled_box hi hg,
    epf_pool_positive hn,fun t => sum_nonneg (fun i h => (hn i h t).2),?_⟩
  intro t ht
  choose y hy hy' using ht
  obtain ⟨i,hi,ha⟩ := hx y hy
  exact (ha _ hy').trans (single_le_sum (f:=fun i => epfShade hm (d i) t)
    (fun j hj => (hn j hj t).2) hi)

end EPFPool

section EPFTally
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a l u v w N m L : ℕ} [NeZero L] {hm : 2^m ∣ L}
    {p : ℕ → ℕ → ℝ} {D E H J K R S T τ α h : ℝ} {c : epfR → ℕ}
    {W : Finset ℕ} {X X' : ℝ → Prop} {P P' : epfG m → Prop}
    {f f' : epfSigned (epfDeck B L)} {g g' : epfSigned (epfTray B L)}
    {A A' : epLaw (epfVec (epfLiftCoord B) (2^m))}

variable {Y : Type} {q : ℕ → Y → ℤ} {Z Z' : Y → Prop}

def epfTally (q : ℕ → Y → ℤ) (Z : Y → Prop) (u : ℕ) (H : ℝ) :=
  ∃ I : Finset ℤ, (I.card:ℝ) ≤ Real.exp H ∧ ∀ x, Z x → q u x ∈ I

lemma epfTally.mono (h : epfTally q Z u H) (hz : ∀ x, Z' x → Z x) (hh : H ≤ J) :
    epfTally q Z' u J := by
  obtain ⟨I,hI,hi⟩ := h
  exact ⟨I,hI.trans (Real.exp_le_exp.mpr hh),fun x h => hi x (hz x h)⟩

lemma epfTally.step (h : epfTally q Z u H) (hq : epfQuota q Z u v J) :
    epfTally q Z v (H+J) := by
  obtain ⟨I,hI,hi⟩ := h
  choose S hs ht using hq
  exact ⟨I.biUnion S,epf_union_count hI (fun i _ => hs i),fun x h =>
    mem_biUnion.mpr ⟨q u x,hi x h,ht _ x h rfl⟩⟩

lemma epfJointPatch.finish
    (hq : epfJointPatch hm B p W c X P u N N H J K)
    (ht : epfTally (epfSTag c) (epfAll X) u S) :
    epfPhysical hm B p u N X P (S+K-180*epgWidth u N) := by
  obtain ⟨_,_,f,D,E,hk,hf,hg⟩ := hq
  obtain ⟨I,hI,hi⟩ := ht
  choose Q hq hg' ha using hg
  have hh (i : epfOfferTag B L) (h : i ∈ I.biUnion Q) : epfIssue hm W u N N f i.2 E := by
    obtain ⟨z,_,he⟩ := mem_biUnion.mp h
    exact hg' z i he
  have hw (y) (hy : epfAll X y) : ∃ i ∈ I.biUnion Q, epfAccept hm N i.2 y := by
    obtain ⟨i,he,_,h⟩ := ha _ y hy rfl
    exact ⟨i,mem_biUnion.mpr ⟨_,hi y hy,he⟩,h⟩
  exact (epf_pool_physical (d:=Prod.snd) hf (epf_union_count hI (fun i _ => hq i)) hh hw).mono
    (fun _ h => h) (fun _ h => h) (by linarith)

lemma epf_floor_tag_mem (u : ℕ) (x : ℝ) :
    (epfFloorTag u x:ℝ) ≤ (2:ℝ)^u*x ∧ (2:ℝ)^u*x < epfFloorTag u x + 1 :=
  Int.floor_eq_iff.mp rfl

lemma epf_floor_tag_span {x y : ℝ} (h : epfFloorTag u x = epfFloorTag u y) :
    |x-y| * 2^u ≤ 1 := by
  have hx := epf_floor_tag_mem u x
  have hy := epf_floor_tag_mem u y
  rw [h] at hx
  rw [← abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^u),← abs_mul,abs_le,sub_mul]
  constructor <;> linarith

noncomputable def epfTagCost (c : epfR → ℕ) : ℝ :=
  Real.log ((Icc (-((∑ j, c j):ℤ)-1) ((∑ j, c j):ℤ)).card:ℝ)

lemma epf_tag_start (c : epfR → ℕ) (h : ∀ x, X x → |x| * 2^u ≤ 1) :
    epfTally (epfSTag c) (epfAll X) u (epfTagCost c) := by
  let M := (∑ j, c j:ℕ)
  let I := Icc (-(M:ℤ)-1) (M:ℤ)
  have he : (0:ℤ) ∈ I := mem_Icc.mpr ⟨by omega,by omega⟩
  have hi : 0 < (I.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨0,he⟩
  refine ⟨I,?_,?_⟩
  · change (I.card:ℝ) ≤ Real.exp (Real.log I.card)
    rw [Real.exp_log hi]
  · intro y hy
    have hh : |(2:ℝ)^u * epgScalar c y| ≤ (M:ℝ) := by
      rw [epgScalar,mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      rw [show (M:ℝ) = ∑ j,(c j:ℝ) by simp [M]]
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^u),
        abs_of_nonneg (Nat.cast_nonneg _)]
      linarith only [mul_le_mul_of_nonneg_left (h _ (hy i)) (Nat.cast_nonneg (α:=ℝ) (c i))]
    obtain ⟨hl,hr⟩ := abs_le.mp hh
    obtain ⟨hf,hf'⟩ := epf_floor_tag_mem u (epgScalar c y)
    rw [epfSTag]
    exact mem_Icc.mpr ⟨by exact_mod_cast (show -(M:ℝ)-1 ≤ epfFloorTag u (epgScalar c y)
      by linarith),by exact_mod_cast hf.trans hr⟩

end EPFTally

section EPFDossier
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω] {M : ℕ → Ω → β} {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

variable (s : epfStory Ω B a K n m r v F D C δ)
variable {c : epfR → ℕ} {E : ℕ → Ω → ℝ}

def epfEventSet (B : Finset ℕ) (u v : ℕ) (U : Finset ℕ) (x : ℝ) :=
  epfSupport B u v x ⊆ U

def epfCatalog (hm : 2^m ∣ L) (B : Finset ℕ) (p : ℕ → ℕ → ℝ)
    (τ α h : ℝ) (c : epfR → ℕ) (u v : ℕ) (U : Finset ℕ) (E : ℝ) : Prop :=
  ∃ (I : Finset ℕ) (R : ℕ → ℝ → Prop), (I.card:ℝ) ≤ Real.exp E ∧
    (∀ x, epfEventSet B u v U x → ∃ j ∈ I, R j x) ∧
    ∀ j ∈ I, ∃ W : Finset ℕ, epfClosed hm B p τ α h W c (R j)
      (fun t => epfEventSet B u v U (epfAngle t)) u v v E

noncomputable def epfStory.table (j : ℕ) (ω : Ω) :=
  s.clock ω j ∩ Ico (epfBegin a v j) (v j)

lemma epfStory.table_ref (j : ℕ) : s.p.Ref (s.label j) (s.table j) := by
  intro x y _ _ h
  change s.y x j = s.y y j at h
  rw [epfStory.table,epfStory.table,epfStory.clock,epfStory.clock,h]

lemma epfStory.route (hv : a ≤ v 0) (hv' : Monotone v) (j : ℕ)
    (ω : Ω) (hj : j ≤ n) (hw : 0 < s.p.w ω) :
    epfEventSet B (epfBegin a v j) (v j) (s.table j ω) (s.theta ω) := by
  obtain ⟨hl,hm⟩ := s.choice _ hw j hj
  have ha : a ≤ epfBegin a v j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact hv.trans (hv' (Nat.zero_le _))
  intro i hi
  obtain ⟨hr,hf⟩ := mem_filter.mp hi
  exact mem_inter.mpr ⟨(s.q j).cover _ hl _ hm (mem_filter.mpr
    ⟨Ico_subset_Ico ha le_rfl hr,hf⟩),hr⟩

lemma epfStory.path_route (hv : a ≤ v 0) (hv' : Monotone v) (j : ℕ)
    (ω : Ω) {t : epfG m} (ht : s.path j ω t) :
    epfEventSet B (epfBegin a v j) (v j) (s.table j ω) (epfAngle t) := by
  have ha : a ≤ epfBegin a v j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact hv.trans (hv' (Nat.zero_le _))
  intro i hi
  obtain ⟨hr,hf⟩ := mem_filter.mp hi
  exact mem_inter.mpr ⟨ht (mem_filter.mpr ⟨Ico_subset_Ico ha le_rfl hr,hf⟩),hr⟩

structure epfDossier (s : epfStory Ω B a K n m r v F D C δ)
    (p : ℕ → ℕ → ℝ) (τ α h : ℝ) (c : epfR → ℕ) (hm : 2^m ∣ L) (E : ℕ → Ω → ℝ) where
  code : ℕ → Ω → ℕ
  height : ℕ → Ω → ℝ
  scalar : ℕ → Ω → ℝ
  peak : ℕ → Ω → ℝ
  size : ∀ j ≤ n, ∀ ω, 0 < s.p.w ω →
    ∃ I : Finset ℕ, (I.card:ℝ) ≤ Real.exp (E j ω) ∧
      ∀ x, 0 < s.p.w x → s.label j x = s.label j ω → code j x ∈ I
  patch : ∀ j ≤ n, ∀ ω, 0 < s.p.w ω → ∃ W : Finset ℕ,
    epfJointPatch hm B p W c (s.restricted (epJoint (s.label j) (code j)) ω)
      (s.path j ω) (epfBegin a v j) (v j) (v j) (height j ω) (scalar j ω) (peak j ω)
  fit : ∀ j ≤ n, ∀ ω, 0 < s.p.w ω →
    epfFit B p τ α h (fun x => x=s.theta ω) (epfBegin a v j) (v j)
      (height j ω) (scalar j ω) (peak j ω) (E j ω)

end EPFDossier
