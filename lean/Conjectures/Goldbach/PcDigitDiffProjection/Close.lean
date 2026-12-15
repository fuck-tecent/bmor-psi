import Conjectures.Goldbach.PcDigitDiffProjection.Ground
import Conjectures.Goldbach.PcDigitDiffProjection.Algebra
import Conjectures.Goldbach.PcDigitDiffProjection.Displays
import Conjectures.Goldbach.PcDigitDiffProjection.Interior
import Conjectures.Goldbach.PcDigitDiffProjection.Instance

namespace DigitCover.Quartic
open Finset
noncomputable section
open scoped ComplexConjugate

open Real Op
variable {ι κ : Type} {n : ℕ}

def rp : ℝ := 8/7
def pq : ℝ := 7/4

theorem rp_pos : 0 < rp := by norm_num [rp]

theorem mink_sum (I : Finset ι) (T : Finset κ) (f : ι → κ → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) :
    (∑ i ∈ I, (∑ j ∈ T, f i j)^pq)^(1/pq) ≤
      ∑ j ∈ T, (∑ i ∈ I, (f i j)^pq)^(1/pq) := by
  classical
  have hp : 1 ≤ pq := by norm_num [pq]
  induction T using Finset.induction_on with
  | empty =>
    simp only [sum_empty,Real.zero_rpow (by norm_num [pq] : pq ≠ 0),sum_const_zero,
      Real.zero_rpow (by norm_num [pq] : 1/pq ≠ 0),le_refl]
  | insert j T hj ih =>
    simp only [sum_insert hj]
    exact (Real.Lp_add_le_of_nonneg I (f:=fun i => f i j) (g:=fun i => ∑ k ∈ T, f i k)
      hp (fun i _ => hf i j) (fun i _ => sum_nonneg fun k _ => hf i k)).trans
        (add_le_add le_rfl ih)

theorem rsquare {x : ℝ} (hx : 0 ≤ x) : (x^rp)^pq = x^2 := by
  rw [← Real.rpow_mul hx,show rp*pq = ((2:ℕ):ℝ) by norm_num [rp,pq],Real.rpow_natCast]

theorem sized_sq (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    size rp n a ^2 = (∑ i ∈ range n, a i ^rp)^pq := by
  rw [size,← Real.rpow_mul_natCast (sum_nonneg fun i _ => rpow_nonneg (ha i) rp),
    show rp⁻¹*↑(2:ℕ) = pq by norm_num [rp,pq]]

theorem mink_sq (I : Finset ι) (f : ι → ℕ → ℝ) (a : ℕ → ℝ) {c : ℝ}
    (hf : ∀ i j, 0 ≤ f i j) (ha : ∀ j, 0 ≤ a j) (hc : 0 ≤ c)
    (h : ∀ j ∈ range n, ∑ i ∈ I, f i j^2 ≤ (c*a j)^2) :
    (∑ i ∈ I, size rp n (f i)^2) ≤ (c*size rp n a)^2 := by
  have hp : 0 < pq := by norm_num [pq]
  have ht := mink_sum I (range n) (fun i j => f i j ^rp)
    (fun i j => rpow_nonneg (hf i j) _)
  simp_rw [rsquare (hf _ _)] at ht
  have hb : (∑ j ∈ range n, (∑ i ∈ I, f i j ^2)^(1/pq)) ≤
      c ^rp * ∑ j ∈ range n, a j ^rp := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    refine (rpow_le_rpow (by positivity) (h j hj) (by positivity : 0 ≤ 1/pq)).trans_eq ?_
    rw [← rsquare (mul_nonneg hc (ha j)),one_div,
      rpow_rpow_inv (rpow_nonneg (mul_nonneg hc (ha j)) rp) hp.ne',mul_rpow hc (ha j)]
  have hh := rpow_le_rpow (rpow_nonneg
    (sum_nonneg fun i _ => rpow_nonneg (sum_nonneg fun j _ => rpow_nonneg (hf i j) _) _) _)
    (ht.trans hb) hp.le
  rw [one_div,rpow_inv_rpow (sum_nonneg fun i _ => rpow_nonneg
    (sum_nonneg fun j _ => rpow_nonneg (hf i j) _) _) hp.ne',
    mul_rpow (rpow_nonneg hc _) (sum_nonneg fun j _ => rpow_nonneg (ha j) _),rsquare hc] at hh
  rw [mul_pow,sized_sq a ha]
  simp_rw [sized_sq _ (hf _)]
  exact hh

end
end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Ribbon.Rig

variable {b : ℕ} [NeZero b] {ι κ : Type}

def scan (T : Finset κ) (a : κ → ZMod b → ℂ) (U : Sheet b) :=
  ∑ x, ∑ y, blade T a x y * U x y

def Layered (E : Sheet b → ℝ) :=
  ∃ (ι κ : Type) (S : Finset ι) (T : Finset κ) (a : ι → κ → ZMod b → ℂ),
    ∀ U, E U = ∑ i ∈ S, ‖scan T (a i) U‖^2

variable {E H : Sheet b → ℝ}

theorem Layered.add (he : Layered E) (hh : Layered H) : Layered (fun U => E U + H U) := by
  obtain ⟨ι,κ,S,T,f,hf⟩ := he
  obtain ⟨ν,μ,A,B,g,hg⟩ := hh
  let a : ι ⊕ ν → κ ⊕ μ → ZMod b → ℂ :=
    Sum.elim (fun i => Sum.elim (f i) (fun _ _ => 0)) (fun j => Sum.elim (fun _ _ => 0) (g j))
  refine ⟨_,_,S.disjSum A,T.disjSum B,a,fun U => ?_⟩
  dsimp only
  rw [hf,hg,sum_disjSum]
  simp only [scan,blade,sum_disjSum,a,Sum.elim_inl,Sum.elim_inr,map_zero,zero_mul,
    sum_const_zero,zero_add,add_zero]

theorem scan_scale (T : Finset κ) (a : κ → ZMod b → ℂ) (U : Sheet b) (t : ℝ) :
    scan T (fun i x => (t:ℂ)*a i x) U = ((t^2:ℝ):ℂ) * scan T a U := by
  simp only [scan,blade,map_mul,Complex.conj_ofReal,mul_sum,Complex.ofReal_pow,sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro i _
  ring

theorem Layered.scale (he : Layered E) {v : ℝ} (hv : 0 ≤ v) :
    Layered (fun U => v * E U) := by
  obtain ⟨ι,κ,S,T,f,hf⟩ := he
  refine ⟨_,_,S,T,fun i j x => (Real.sqrt (Real.sqrt v):ℂ)*f i j x,fun U => ?_⟩
  dsimp only
  rw [hf,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [scan_scale,Real.sq_sqrt (Real.sqrt_nonneg _),norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hv]

theorem Layered.congr (he : Layered E) (h : ∀ U, E U = H U) : Layered H :=
  funext h ▸ he


def χ (j : ℕ) (x : ZMod b) := e ((j:ℝ)*x.val/b)

theorem χ_norm (j : ℕ) (x : ZMod b) : ‖χ j x‖=1 := e_norm' _

theorem χ_add (j : ℕ) (x y : ZMod b) : χ j (x+y) = χ j x * χ j y := by
  have h := NeZero.pos b
  rw [χ,χ,χ,←e_add']
  have he (a c d : ℕ) (h : a+c=d) :
      (j:ℝ)*a/b+(j:ℝ)*c/b=j*(d:ℝ)/b := by subst d;push_cast;ring
  rcases wrap x y with h1|h1
  · rw [he _ _ _ h1]
  rw [he _ _ _ h1,←he (x+y).val b _ rfl,mul_div_cancel_right₀ _ (by positivity),e_add',e_nat',mul_one]

theorem χ_diff (j : ℕ) (x t : ZMod b) :
    conj (χ j x) * χ j (x+t) = χ j t := by
  rw [χ_add,←mul_assoc,Complex.conj_mul',χ_norm]
  norm_num

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Ribbon.Rig

variable {b m : ℕ} [NeZero b] {ι κ : Type}

def cyclic (f : ZMod b → ℂ) (j : ℕ) := ∑ x, f x * χ j x

theorem cyclic_price (f : ZMod b → ℂ) :
    (∑ x, ‖f x‖^2) = (b:ℝ)⁻¹ * ∑ j ∈ range b, ‖cyclic f j‖^2 := by
  have hb := NeZero.pos b
  have h : (b:ℝ) ≠ 0 := by positivity
  have he (j : ℕ) : ft b (fun i => f i) j = (b:ℂ)⁻¹ * cyclic f j := by
    rw [ft,cyclic,cyclic_sum]
    refine congrArg ((b:ℂ)⁻¹ * ·) ?_
    refine sum_congr rfl fun i hi => ?_
    simp only [χ,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi)]
  have ht := parsevalFt hb (fun i => f i)
  simp only [he,norm_mul,norm_inv,Complex.norm_natCast,mul_pow,←mul_sum] at ht
  rw [cyclic_sum (fun x => ‖f x‖^2)]
  field_simp at ht ⊢
  linarith

end
end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Ribbon.Rig

variable {b m : ℕ} [NeZero b] {ι κ : Type}

theorem masked_scan (q : ZMod b → ZMod b → ℝ) (T : Finset κ) (a : κ → ZMod b → ℂ)
    (ha : ∀ x y, blade T a x y = (q x y:ℂ)) (U : Sheet b) (j : ℕ) :
    cyclic (masked q U) j = scan T (fun i x => conj (χ j x) * a i x) U := by
  have he (x t : ZMod b) :
      blade T (fun i x => conj (χ j x) * a i x) x (x+t) = χ j t * q x (x+t) := by
    rw [←ha,←χ_diff j x,blade,blade,mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [map_mul,starRingEnd_self_apply]
    ring
  simp only [cyclic,masked,sum_mul,scan]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply Fintype.sum_equiv (Equiv.addLeft x)
  intro t
  rw [show (Equiv.addLeft x) t = x+t from rfl,he]
  ring

def mode (q : ZMod b → ZMod b → ℝ) (U : Sheet b) :=
  ∑ t, ‖masked q U t‖^2

theorem mode_ok (q : ZMod b → ZMod b → ℝ) (T : Finset κ) (a : κ → ZMod b → ℂ)
    (ha : ∀ x y, blade T a x y = (q x y:ℂ)) : Layered (mode q) := by
  have h : Layered (fun U => ∑ j ∈ range b, ‖cyclic (masked q U) j‖^2) :=
    ⟨_,_,range b,T,fun j i x => conj (χ j x) * a i x,
      fun U => sum_congr rfl (fun j _ => congrArg (fun z : ℂ => ‖z‖^2) (masked_scan q T a ha U j))⟩
  exact (h.scale (inv_nonneg.mpr (Nat.cast_nonneg b))).congr (fun U => (cyclic_price _).symm)

def color (m : ℕ) (a : ℕ → ℝ) (i : ℕ) (x : ZMod b) :=
  if x.val < m ∧ x.val % 2=i then (a x.val:ℂ) else 0

theorem color_eq (m : ℕ) (a : ℕ → ℝ) (x y : ZMod b) :
    blade (range 2) (color m a) x y =
      if valid m x y then ((a x.val * a y.val:ℝ):ℂ) else 0 := by
  unfold blade
  rw [sum_eq_single (x.val % 2)]
  · simp only [color,valid,apply_ite _,map_zero,Complex.conj_ofReal,Complex.ofReal_mul]
    split_ifs <;> simp_all <;> omega
  · intro i _ hi
    simp [color,Ne.symm hi]
  simp [Nat.mod_lt _ (by decide : 0<2)]

theorem slice_ok (m : ℕ) (z : ℝ) (x y : ZMod b) :
    blade (range 2) (color m (fun k => z^(k/2))) x y = (slice m z x y:ℂ) := by
  rw [color_eq,slice,pow_add]
  split <;> simp

theorem flipped_ok (m : ℕ) (z : ℝ) (x y : ZMod b) :
    blade (range 2) (color m (fun k => z^((m-1-k)/2))) x y = (flipped m z x y:ℂ) := by
  rw [color_eq,flipped,pow_add]
  split <;> simp


theorem mode_pair (q r : ZMod b → ZMod b → ℝ) (T : Finset κ) (V : Finset ι)
    (a : κ → ZMod b → ℂ) (d : ι → ZMod b → ℂ)
    (ha : ∀ x y, blade T a x y = (q x y:ℂ)) (hd : ∀ x y, blade V d x y = (r x y:ℂ)) :
    Layered (fun U => ∑ t, ‖masked q U t + masked r U t‖^2) := by
  have he (x y) : blade (T.disjSum V) (Sum.elim a d) x y = ((q x y + r x y:ℝ):ℂ) := by
    rw [Complex.ofReal_add,←ha,←hd,blade,sum_disjSum]
    rfl
  refine (mode_ok (fun x y => q x y + r x y) _ _ he).congr ?_
  intro U
  simp only [mode,masked,Complex.ofReal_add,add_mul,sum_add_distrib]

theorem work_layer {f : Roll} {l : ℕ} (m : ℕ) (hf : f.Ok l) :
    Layered (fun U : Sheet b => (lens m f U).work f) := by
  have hq := slice_ok (b:=b) m f.z
  have hr := flipped_ok (b:=b) m f.z
  have h1 := ((mode_ok _ _ _ hq).add (mode_ok _ _ _ hr)).scale hf.ap
  have h2 := (mode_pair _ _ _ _ _ _ hq hr).scale (div_nonneg (sub_nonneg.mpr hf.ac) (by norm_num : (0:ℝ) ≤ 2))
  refine ((h1.add h2).scale (mul_nonneg hf.gp.le hf.vp.le)).congr ?_
  intro U
  simp only [Trail.work,blendSum,lens,blend,mode,sum_add_distrib,mul_sum,mul_add]

def focused (q : ZMod b → ℝ) (k x : ZMod b) : ℂ :=
  if x=k then (Real.sqrt (q k):ℂ) else 0

theorem focused_scan (q : ZMod b → ℝ) (hq : ∀ x, 0 ≤ q x) (U : Sheet b) :
    scan univ (focused q) U = ∑ x, (q x:ℂ)*U x x := by
  have he (x y : ZMod b) :
      blade univ (focused q) x y = if x=y then (q x:ℂ) else 0 := by
    rw [blade,sum_eq_single x]
    · by_cases hxy : x=y
      · subst y
        simp only [focused,↓reduceIte,Complex.conj_ofReal,←Complex.ofReal_mul,Real.mul_self_sqrt (hq x)]
      simp [focused,hxy,Ne.symm hxy]
    · intro k _ hk
      simp [focused,Ne.symm hk]
    simp
  simp only [scan,he,ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]

theorem drop_layer (w : Tier) (m l : ℕ) :
    Layered (fun U : Sheet b => ∑ i ∈ range l, ‖flatD w m l U i‖^2) := by
  refine ⟨_,_,range l,univ (α:=ZMod b),fun i => focused (dropD w m l i),fun U => ?_⟩
  refine sum_congr rfl fun i hi => ?_
  have hq (x : ZMod b) : 0 ≤ dropD w m l i x := by
    unfold dropD
    split
    · exact div_nonneg (Nat.cast_nonneg _) unitpos.le
    exact le_rfl
  rw [focused_scan _ hq]
  rfl

theorem exp_layer {w : Tier} {l : ℕ} (hw : Ready w m l) :
    Layered (b:=b) (expFee w m l) := by
  have hh := ((drop_layer (b:=b) w m l).scale (inv_nonneg.mpr hw.pos.1.le)).add
    (work_layer m hw.first)
  refine ((hh.add (work_layer m hw.second)).scale
    (div_nonneg hw.pos.2.le (Nat.cast_nonneg m))).congr (fun U => ?_)
  simp only [expFee,sweepFee,div_eq_inv_mul]

theorem fee_layer {r : Rig} [NeZero r.p.b] (h : r.Params) : Layered (fun U => boundFee r.p U) :=
  (exp_layer h.loReady).add (exp_layer h.hiReady)

def pinFee (U : Sheet b) := ‖U 0 0‖^2

theorem pin_layer : Layered (b:=b) pinFee := by
  let a := fun (_ : ℕ) (x : ZMod b) => if x=0 then (1:ℂ) else 0
  refine ⟨_,_,({0} : Finset ℕ),({0} : Finset ℕ),fun _ => a,fun U => ?_⟩
  simp [pinFee,scan,blade,a,ite_mul,apply_ite _]


theorem sum_turn {α β γ δ M : Type} [AddCommMonoid M]
    (S : Finset α) (T : Finset β) (U : Finset γ) (V : Finset δ)
    (f : α → β → γ → δ → M) :
    (∑ a ∈ S, ∑ b ∈ T, ∑ c ∈ U, ∑ d ∈ V, f a b c d) =
      ∑ c ∈ U, ∑ d ∈ V, ∑ a ∈ S, ∑ b ∈ T, f a b c d := by
  have he := sum_comm (s:=S ×ˢ T) (t:=U ×ˢ V)
    (f:=fun i j => f i.1 i.2 j.1 j.2)
  simpa only [sum_product] using he

theorem scan_blade (T : Finset κ) (a : κ → ZMod b → ℂ) (S : Finset ι)
    (F : ι → ZMod b → ℂ) :
    scan T a (blade S F) = ((∑ i ∈ S, ∑ k ∈ T, ‖∑ x, a k x * F i x‖^2:ℝ):ℂ) := by
  simp only [scan,blade,Complex.ofReal_sum,Complex.ofReal_pow,←Complex.mul_conj',map_sum,map_mul,
    sum_mul,mul_sum]
  conv_rhs => rw [sum_turn,sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  ring

end
end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Ribbon.Rig

variable {b h : ℕ} [NeZero b] {ι κ α β : Type}

structure Cloth (α : Type) where
  L : Type
  J : Type
  S : Finset L
  T : Finset J
  a : L → J → α → ℂ

def Cloth.worth (C : Cloth α) [Fintype α] (V : Finset κ) (G : κ → α → ℂ) (l : C.L) :=
  ∑ j ∈ V, ∑ k ∈ C.T, ‖∑ x, C.a l k x * G j x‖^2

theorem Cloth.worth_nn (C : Cloth α) [Fintype α] (V : Finset κ) (G : κ → α → ℂ) (l : C.L) :
    0 ≤ C.worth V G l := by unfold worth; positivity

def Cloth.factor (C : Cloth (ZMod b)) (E : Sheet b → ℝ) :=
  ∀ U, E U = ∑ i ∈ C.S, ‖scan C.T (C.a i) U‖^2

theorem worth_eval {C : Cloth (ZMod b)} {E : Sheet b → ℝ} (he : C.factor E)
    (V : Finset κ) (G : κ → ZMod b → ℂ) :
    ∑ i ∈ C.S, (C.worth V G i)^2 = E (blade V G) := by
  rw [he]
  simp only [scan_blade,Complex.norm_real,Real.norm_eq_abs,sq_abs,Cloth.worth]

def weave (C : Cloth (Axes b h)) (D : Cloth (ZMod b)) : Cloth (Axes b (h+1)) where
  L := C.L × D.L
  J := C.J × D.J
  S := C.S ×ˢ D.S
  T := C.T ×ˢ D.T
  a l k x := C.a l.1 k.1 (initF x) * D.a l.2 k.2 (lastF x)

theorem peel_all {M : Type} [AddCommMonoid M] (f : Axes b (h+1) → M) :
    ∑ x, f x = ∑ x : Axes b h, ∑ y, f (snocF x y) := by
  have hu (n : ℕ) : Fintype.piFinset (fun _ : Fin n => (univ : Finset (ZMod b))) = univ := by
    ext x
    simp [Fintype.mem_piFinset]
  have hp := peel (fun _ => (univ : Finset (ZMod b))) f
  simpa only [initF,lastF,hu] using hp

def shrink (D : Cloth (ZMod b)) (G : κ → Axes b (h+1) → ℂ) (l : D.L)
    (j : κ × D.J) (x : Axes b h) := ∑ y, D.a l j.2 y * G j.1 (snocF x y)

def widen (C : Cloth (Axes b h)) (G : κ → Axes b (h+1) → ℂ) (l : C.L)
    (j : κ × C.J) (y : ZMod b) := ∑ x, C.a l j.2 x * G j.1 (snocF x y)

theorem fst_snoc (x : Axes b h) (a : ZMod b) : initF (snocF x a) = x := by
  funext i
  simp [initF,snocF]

theorem weave_low (C : Cloth (Axes b h)) (D : Cloth (ZMod b)) (V : Finset κ)
    (G : κ → Axes b (h+1) → ℂ) (i : C.L) (j : D.L) :
    (weave C D).worth V G (i,j) = C.worth (V ×ˢ D.T) (shrink D G j) i := by
  simp only [weave,Cloth.worth,sum_product,shrink,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [peel_all]
  simp_rw [fst_snoc]
  simp only [initF,lastF,snocF,Fin.snoc_castSucc,Fin.snoc_last,mul_assoc]

theorem weave_high (C : Cloth (Axes b h)) (D : Cloth (ZMod b)) (V : Finset κ)
    (G : κ → Axes b (h+1) → ℂ) (i : C.L) (j : D.L) :
    (weave C D).worth V G (i,j) = D.worth (V ×ˢ C.T) (widen C G i) j := by
  simp only [weave,Cloth.worth,sum_product,widen,mul_sum]
  refine sum_congr rfl fun v _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [peel_all,sum_comm]
  simp_rw [fst_snoc]
  simp only [initF,lastF,snocF,Fin.snoc_castSucc,Fin.snoc_last,mul_assoc,mul_left_comm]

end
end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Ribbon.Rig
variable {b h : ℕ} [NeZero b] {ι κ : Type}

def close (P : Panel b h) (V : Finset κ) (G : κ → Axes b h → ℂ)
    (y z : DigitCover.D h) :=
  ∑ x, ∑ u, (block P y z x u:ℂ)*(∑ j ∈ V, G j x*conj (G j u))

def upmat (P : Panel b h) (V : Finset κ) (G : κ → Axes b (h+1) → ℂ)
    (y z : DigitCover.D h) (a d : ZMod b) :=
  ∑ x, ∑ u, (block P y z x u:ℂ)*(∑ j ∈ V, G j (snocF x a)*conj (G j (snocF u d)))

theorem close_split (P : Panel b (h+1)) (V : Finset κ) (G : κ → Axes b (h+1) → ℂ)
    (y z : DigitCover.D h) (i j : ℕ) :
    close P V G (snocF y i) (snocF z j) =
    evaluation ((lastF P).K i j) (upmat (initF P) V G y z) := by
  have he (x u : Axes b h) (a d : ZMod b) :
      block P (snocF y i) (snocF z j) (snocF x a) (snocF u d) =
        block (initF P) y z x u * (lastF P).K i j a d := by
    rw [block,Fin.prod_univ_castSucc]
    simp only [snocF,Fin.snoc_castSucc,Fin.snoc_last]
    rfl
  unfold close
  rw [peel_all]
  conv_lhs =>
    enter [2,x,2,a]
    rw [peel_all]
  rw [sum_comm]
  simp only [evaluation,upmat,mul_sum,he,Complex.ofReal_mul]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun u _ => sum_congr rfl fun k _ => ?_
  ring


theorem shrink_close (P : Panel b h) (D : Cloth (ZMod b)) (V : Finset κ)
    (G : κ → Axes b (h+1) → ℂ) (y z : DigitCover.D h) (l : D.L) :
    scan D.T (D.a l) (upmat P V G y z) = close P (V ×ˢ D.T) (shrink D G l) y z := by
  simp only [scan,upmat,mul_sum]
  rw [sum_turn]
  simp only [close,shrink,sum_product,map_sum,map_mul,sum_mul,mul_sum,blade]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
  conv_lhs => rw [sum_turn]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun d _ => ?_
  ring

def applies (q : Site) (P : Port b) (E : Sheet b → ℝ) :=
  ∀ (ι : Type) (I : Finset ι) (U : ι → Sheet b),
    (∑ i ∈ range (spanX q), ∑ j ∈ range (spanX q),
      stack I (fun v => evaluation (P.K i j) (U v))) ≤
      (spanX q:ℝ)*Real.sqrt (∑ v ∈ I, E (U v))

def low (p : Board h) (P : Panel b h) (C : Cloth (Axes b h)) :=
  ∀ (ι κ : Type) (I : Finset ι) (V : Finset κ) (G : ι → κ → Axes b h → ℂ),
    (∑ y ∈ AY p, ∑ z ∈ AY p, stack I (fun i => close P V (G i) y z)) ≤
    (∏ j, (spanX (p j):ℝ)) * Real.sqrt (∑ i ∈ I, ∑ l ∈ C.S, C.worth V (G i) l ^2)


theorem low_step {p : Board (h+1)} {P : Panel b (h+1)} {E : Sheet b → ℝ}
    {C : Cloth (Axes b h)} {D : Cloth (ZMod b)}
    (hl : low (initF p) (initF P) C) (ha : applies (lastF p) (lastF P) E)
    (hd : D.factor E) : low p P (weave C D) := by
  intro ι κ I V G
  let L : ι × D.L → κ × D.J → Axes b h → ℂ := fun i => shrink D (G i.1) i.2
  have hh := mul_le_mul_of_nonneg_left (hl _ _ (I ×ˢ D.S) (V ×ˢ D.T) L)
    (Nat.cast_nonneg (α:=ℝ) (spanX (lastF p)))
  refine le_trans ?_ (hh.trans_eq ?_)
  · unfold AY
    rw [peel,mul_sum]
    refine sum_le_sum fun y hy => ?_
    simp_rw [peel (fun i => range (spanX (p i)))]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun z hz => ?_
    simp only [close_split]
    have he := ha ι I (fun i => upmat (initF P) V (G i) y z)
    unfold Cloth.factor at hd
    simp_rw [hd,shrink_close] at he
    simp only [stack,sum_product,L]
    exact he
  rw [Fin.prod_univ_castSucc,←mul_assoc,mul_comm (spanX (lastF p):ℝ)]
  congr 2
  rw [sum_product]
  refine sum_congr rfl fun i _ => ?_
  change _ = ∑ l ∈ C.S ×ˢ D.S, (weave C D).worth V (G i) l ^2
  rw [sum_product,sum_comm]
  simp only [weave_low,L]

def seed (b : ℕ) : Cloth (Axes b 0) :=
  ⟨Unit,Unit,{()},{()},fun _ _ _ => 1⟩

theorem low_start (p : Board 0) (P : Panel b 0) : low p P (seed b) := by
  intro ι κ I V G
  have he : AY p = {default} := by
    ext x
    exact iff_of_true (Fintype.mem_piFinset.mpr fun i => Fin.elim0 i)
      (mem_singleton.mpr (Subsingleton.elim ..))
  have hx : (univ : Finset (Axes b 0)) = {default} := by
    ext x
    exact iff_of_true (mem_univ _) (mem_singleton.mpr (Subsingleton.elim ..))
  simp only [he,stack,close,block,seed,Cloth.worth,hx,sum_singleton,
    Fin.prod_univ_zero,Complex.ofReal_one,one_mul,Complex.mul_conj',← Complex.ofReal_pow,
    ←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact le_rfl

theorem plain_applies {q : Site} (hq : q.pin = true) : applies q (plain b) pinFee := by
  intro ι I U
  simp [spanX,hq,plain,stack,evaluation,pinFee,ZMod.val_eq_zero,ite_and,apply_ite Complex.ofReal,ite_mul]

theorem bright_applies {r : Rig} [NeZero r.p.b] {q : Site} (hq : spanX q = r.p.m)
    (hr : r.Params) : applies q (bright r.p) (fun U => boundFee r.p U) := by
  intro ι I U
  have he := (gate_bound hr I U).2.2
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at he
  rw [hq]
  exact he

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Op Ribbon.Rig
variable {b h : ℕ} [NeZero b] {ι κ : Type}

def fft (f : ℕ → ℂ) (x : ZMod b) :=
  ∑ i ∈ range b, tone b i x.val * f i

def turn (θ : ℝ) (f : ℕ → ℂ) (x : ZMod b) :=
  e (-(θ*x.val)) * fft f x

def tune (θ : Fin h → ℝ) (f : ℕ → ℂ) (x : Axes b h) :=
  ∑ i ∈ range (b^h), (∏ j, e (-(θ j * (x j).val)) * wave b h j i (x j).val) * f i

def parts (b : ℕ) (f : ℕ → ℂ) (u i : ℕ) := f (u+b*i)

theorem tune_split (θ : Fin (h+1) → ℝ) (f : ℕ → ℂ) (x : Axes b h) (y : ZMod b) :
    tune θ f (snocF x y) = turn (lastF θ)
      (fun u => tune (descend b θ u) (parts b f u) x) y := by
  have hb := NeZero.pos b
  have hem (t : ℝ) (u i : ℕ) (j : Fin h) (a : ℕ) :
      e (-(t * (a:ℝ))) * wave b (h+1) j.castSucc (u+b*i) a =
      e (-((t + (u:ℝ)*b^j.val/(b:ℝ)^(h+1)) * (a:ℝ))) * wave b h j i a := by
    simpa only [one_mul,Int.cast_natCast] using entry_lower hb t u i j (a:ℤ) 1
  rw [tune,pow_succ,split_digits hb]
  simp only [turn,fft,tune,mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_castSucc]
  simp only [snocF,Fin.snoc_castSucc,Fin.snoc_last,hem,wave_top hb,descend,lastF,parts]
  ring

def separated (V : Finset κ) (f : κ → ℕ → ℂ) (u : ℕ) := ∑ j ∈ V, ‖f j u‖^2
theorem sep_nn (V : Finset κ) (f : κ → ℕ → ℂ) (u : ℕ) : 0 ≤ separated V f u :=
  sum_nonneg fun _ _ => sq_nonneg _

def stepPrice (E : Sheet b → ℝ) (c : ℝ) :=
  ∀ (κ : Type) (V : Finset κ) (θ : ℝ) (f : κ → ℕ → ℂ),
    E (blade V (fun j => turn θ (f j))) ≤ (c*size rp b (separated V f))^2

def high (c : ℝ) (C : Cloth (Axes b h)) :=
  ∀ (κ : Type) (V : Finset κ) (θ : Fin h → ℝ) (f : κ → ℕ → ℂ),
    (∑ l ∈ C.S, C.worth V (fun j => tune θ (f j)) l ^2) ≤
    (c*size rp (b^h) (separated V f))^2

def carry (C : Cloth (Axes b h)) (θ : Fin (h+1) → ℝ) (f : κ → ℕ → ℂ)
    (l : C.L) (j : κ × C.J) (u : ℕ) :=
  ∑ x, C.a l j.2 x * tune (descend b θ u) (parts b (f j.1) u) x

theorem carry_turn (C : Cloth (Axes b h)) (θ : Fin (h+1) → ℝ) (f : κ → ℕ → ℂ)
    (l : C.L) :
    widen C (fun j => tune θ (f j)) l = fun j => turn (lastF θ) (carry C θ f l j) := by
  funext j y
  simp only [widen,tune_split,turn,fft,carry,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
  ring

theorem carry_sep (C : Cloth (Axes b h)) (V : Finset κ) (θ : Fin (h+1) → ℝ)
    (f : κ → ℕ → ℂ) (l : C.L) (u : ℕ) :
    separated (V ×ˢ C.T) (carry C θ f l) u =
    C.worth V (fun j => tune (descend b θ u) (parts b (f j) u)) l := by
  rw [separated,sum_product]
  rfl


theorem high_step {C : Cloth (Axes b h)} {D : Cloth (ZMod b)} {a c : ℝ}
    {E : Sheet b → ℝ} (hc : 0 ≤ c) (hh : high c C)
    (hd : D.factor E) (hp : stepPrice E a) : high (c*a) (weave C D) := by
  intro κ V θ f
  let g : C.L → ℕ → ℝ := fun l => separated (V ×ˢ C.T) (carry C θ f l)
  have hb (u : ℕ) (_ : u ∈ range b) :
      ∑ l ∈ C.S, g l u ^2 ≤ (c * subsize b h rp (separated V f) u)^2 := by
    simp only [g,carry_sep]
    exact hh κ V (descend b θ u) (fun j => parts b (f j) u)
  have hm := mink_sq C.S g (subsize b h rp (separated V f)) (fun i => sep_nn _ _)
    (fun u => size_nonneg _ _ _ (fun i => sep_nn V f (u+b*i))) hc hb
  rw [size_split (NeZero.pos b) rp_pos _ (sep_nn V f)] at hm
  have he := mul_le_mul_of_nonneg_left hm (sq_nonneg a)
  refine le_trans ?_ (he.trans_eq (by ring))
  change ∑ l ∈ C.S ×ˢ D.S, (weave C D).worth V (fun j => tune θ (f j)) l ^2 ≤ _
  rw [sum_product,mul_sum]
  refine sum_le_sum fun l _ => ?_
  simp_rw [weave_high,carry_turn,worth_eval hd]
  rw [←mul_pow]
  exact hp _ _ _ _

theorem high_start : high 1 (seed b) := by
  intro κ V θ f
  have hu : (univ : Finset (Axes b 0)) = {default} := by
    ext x
    exact iff_of_true (mem_univ _) (mem_singleton.mpr (Subsingleton.elim ..))
  simp only [seed,Cloth.worth,tune,sum_singleton,hu,one_mul,Fin.prod_univ_zero,pow_zero,
    sum_range_one,size,Real.rpow_rpow_inv (sep_nn V f 0) rp_pos.ne']
  exact le_rfl

theorem both {p : Board h} {P : Panel b h} {E : Fin h → Sheet b → ℝ} {c : Fin h → ℝ}
    (hc : ∀ i, 0 ≤ c i) (ha : ∀ i, applies (p i) (P i) (E i))
    (hl : ∀ i, Layered (E i)) (hf : ∀ i, stepPrice (E i) (c i)) :
    ∃ C : Cloth (Axes b h), low p P C ∧ high (∏ i, c i) C := by
  induction h with
  | zero =>
    rw [Fin.prod_univ_zero]
    exact ⟨seed b,low_start p P,high_start⟩
  | succ h ih =>
    obtain ⟨C,hd,he⟩ := ih (p:=initF p) (P:=initF P) (E:=initF E) (c:=initF c)
      (fun i => hc _) (fun i => ha _) (fun i => hl _) (fun i => hf _)
    obtain ⟨ι,κ,S,T,u,hu⟩ := hl (Fin.last h)
    let D : Cloth (ZMod b) := ⟨ι,κ,S,T,u⟩
    rw [Fin.prod_univ_castSucc]
    exact ⟨weave C D,low_step hd (ha _) hu,
      high_step (prod_nonneg fun _ _ => hc _) he hu (hf _)⟩

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Op Ribbon.Rig
variable {b h : ℕ} [NeZero b] {p : Board h} {P : Panel b h}

def liftFt (p : Board h) (b : ℕ) (F : ℕ → ℂ) (u : ℕ) :=
  (∏ i, wave b h i u (start (p i))) * ft (b^h) F u

theorem lift_norm (p : Board h) (b : ℕ) (F : ℕ → ℂ) (u : ℕ) :
    ‖liftFt p b F u‖ = ‖ft (b^h) F u‖ := by
  simp [liftFt,norm_prod,wave,e_norm']

theorem physical_tune (hp : ∀ i, (p i).Good b) (F : ℕ → ℂ) {x : Axes b h}
    (hx : active p x) : physical p F x = tune 0 (liftFt p b F) x := by
  have hu : vals b (fun i => start (p i)+(x i).val) < b^h := by
    refine digit_lt _ fun i => (p i).left_lt _ (hp i) ?_
    rw [mem_left]
    exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left (hx i) _⟩
  rw [physical,invFt (pow_pos (NeZero.pos b) _) hu F,tune]
  refine sum_congr rfl fun u _ => ?_
  simp only [liftFt,Pi.zero_apply,zero_mul,neg_zero,show e 0 = 1 by simp [e],one_mul]
  rw [←mul_assoc,←prod_mul_distrib]
  conv_rhs =>
    arg 1
    arg 2
    ext i
    rw [mul_comm,wave_sum,←Nat.cast_add]
  rw [wave_product,mul_comm]

theorem burden_tune (hp : ∀ i, (p i).Good b) (hg : ∀ i, Guards (p i) (P i))
    (F : ℕ → ℂ) :
    burden p P (physical p F) = burden p P (tune 0 (liftFt p b F)) := by
  refine sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
  apply congrArg norm
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
  by_cases hv : active p x ∧ active p u
  · rw [physical_tune hp F hv.1,physical_tune hp F hv.2]
  rw [block_off hg hy hz hv,Complex.ofReal_zero,zero_mul,zero_mul]


theorem burden_fft {c : ℝ} {C : Cloth (Axes b h)} (hc : 0 ≤ c)
    (hl : low p P C) (hh : high c C) (f : ℕ → ℂ) :
    burden p P (tune 0 f) ≤ (∏ i, (spanX (p i):ℝ)) * (c*size rp (b^h) (fun i => ‖f i‖^2)) := by
  have h1 := hl Unit Unit {()} {()} (fun _ _ => tune 0 f)
  have h2 := hh Unit {()} 0 (fun _ => f)
  unfold separated at h2
  simp only [separated,sum_singleton] at h2
  simp only [stack,close,sum_singleton,Real.sqrt_sq (norm_nonneg _)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hc (size_nonneg _ _ _ fun _ => sq_nonneg _),h2⟩

theorem full_fft {c : Fin h → ℝ} {E : Fin h → Sheet b → ℝ}
    (hp : ∀ i, (p i).Good b) (hg : ∀ i, Guards (p i) (P i))
    (hc : ∀ i, 0 ≤ c i) (ha : ∀ i, applies (p i) (P i) (E i))
    (hl : ∀ i, Layered (E i)) (hf : ∀ i, stepPrice (E i) (c i))
    (F G : ℕ → ℂ) {M : ℝ} (hG : ∀ y ∈ range (b^h), ‖G y‖ ≤ M) :
    energy p b 2 F G ≤ size rp (b^h) (fun i => ‖ft (b^h) F i‖^2) *
      ((∏ i, (spanX (p i):ℝ) * c i)*M^2) := by
  obtain ⟨C,h1,h2⟩ := both hc ha hl hf
  have hx := total_bound hp hg F G hG
  rw [burden_tune hp hg] at hx
  have he := burden_fft (prod_nonneg fun _ _ => hc _) h1 h2 (liftFt p b F)
  simp_rw [lift_norm] at he
  refine hx.trans ((mul_le_mul_of_nonneg_right he (sq_nonneg M)).trans_eq ?_)
  rw [prod_mul_distrib]
  ring

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Op Real Ribbon.Rig
variable {b h : ℕ} [NeZero b] {p : Board h} {P : Panel b h}

theorem rp_index : rp = index 7 := by norm_num [rp,index]

theorem pin_step : stepPrice (b:=b) pinFee (pinCost b 7) := by
  intro κ V θ f
  have hu (j : κ) : turn θ (f j) (0:ZMod b) = ∑ i ∈ range b, f j i := by
    simp [turn,fft,tone,e]
  have he := sum_bound (b:=b) (by decide : 0 < 7) (separated V f) (sep_nn _ _)
  have hi : ‖blade V (fun j => turn θ (f j)) (0:ZMod b) 0‖ =
      ∑ j ∈ V, ‖∑ i ∈ range b, f j i‖^2 := by
    simp only [blade,hu,Complex.mul_conj',←Complex.ofReal_pow,←Complex.ofReal_sum,
      Complex.norm_real,Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  rw [pinFee,hi,rp_index]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine (sum_le_sum fun j _ => finite_bound b (f j)).trans ?_
  rw [←mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg b)).trans_eq ?_
  rw [pinCost]
  ring

def freeCost (b m : ℕ) := (m:ℝ) * (b:ℝ)^(4847/80000:ℝ)

def ticket (p : Site) (b : ℕ) (c : ℝ) :=
  ((spanX p:ℝ)*c)^8 ≤ ((p.left.card:ℝ)*p.right.card)^8 *
    ((b:ℝ)^(4847/10000:ℝ) * (if p.pin then (b:ℝ)^9 else 1))

theorem pin_ticket {q : Site} (hq : q.pin = true) : ticket q b (pinCost b 7) := by
  have h : factor b 7 ^ 8 = (b:ℝ) := by
    rw [factor,← rpow_natCast (_^(_ : ℝ)),rpow_inv_rpow (by positivity) (by positivity)]
  simp only [ticket,spanX,Site.left,Site.right,hq,ite_true,card_singleton,Nat.cast_one,
    one_mul,one_pow,pinCost,mul_pow,h]
  rw [← pow_succ]
  exact le_mul_of_one_le_left (by positivity)
    (one_le_rpow (by exact_mod_cast NeZero.pos b) (by norm_num))

theorem free_ticket {q : Site} (hq : q.pin ≠ true) : ticket q b (freeCost b q.m) := by
  simp only [ticket,spanX,Site.left,Site.right,hq,↓reduceIte,Nat.card_Ico,
    Nat.add_sub_cancel_left,mul_one,freeCost,←mul_assoc,mul_pow (_*_ : ℝ),
    ←rpow_mul_natCast (Nat.cast_nonneg (α:=ℝ) b)]
  norm_num

structure Issue (q : Site) (u : Port b) (E : Sheet b → ℝ) (c : ℝ) : Prop where
  good : Guards q u
  nn : 0 ≤ c
  act : applies q u E
  form : Layered E
  pay : stepPrice E c
  tax : ticket q b c

def Available (q : Site) (b : ℕ) [NeZero b] :=
  ∃ (u : Port b) (E : Sheet b → ℝ) (c : ℝ), Issue q u E c

theorem pin_issue {q : Site} (hq : q.pin = true) : Available q b :=
  ⟨_,_,_,plain_guards hq,by unfold pinCost factor; positivity,plain_applies hq,
    pin_layer,pin_step,pin_ticket hq⟩

theorem free_issue {r : Rig} [NeZero r.p.b] {q : Site} (hq : q.pin ≠ true)
    (hm : q.m = r.p.m) (hr : r.Params)
    (he : stepPrice (fun U => boundFee r.p U) (freeCost r.p.b r.p.m)) : Available q r.p.b := by
  refine ⟨_,_,_,bright_guards hq hm hr,?_,bright_applies ?_ hr,fee_layer hr,he,?_⟩
  · unfold freeCost
    positivity
  · simp [spanX,hq,hm]
  rw [←hm]
  exact free_ticket hq

end
end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Op Real Ribbon.Rig
variable {b h : ℕ} [NeZero b] {p : Board h} {P : Panel b h}

theorem spent {c : Fin h → ℝ} {E : Fin h → Sheet b → ℝ}
    (hw : ∀ i, Issue (p i) (P i) (E i) (c i)) (U : Finset (Fin h))
    (hf : ∀ j, (p j).pin = true ↔ j ∈ U) :
    (∏ i, (spanX (p i):ℝ)*c i)^8 ≤
      ((box p).card:ℝ)^8 * ((b:ℝ)^(4847/10000:ℝ))^h * ((b:ℝ)^9)^U.card := by
  have he := prod_le_prod₀ (s:=univ)
    (fun i _ => pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw i).nn) 8)
    (fun i _ => (hw i).tax)
  have hr : (∏ j, if (p j).pin then (b:ℝ)^9 else 1) = ((b:ℝ)^9)^U.card := by
    have e : univ.filter (fun j => (p j).pin = true) = U := by ext; simp [hf]
    rw [prod_ite,e,prod_const,prod_const_one,mul_one]
  rw [prod_pow,prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,hr,
    prod_const,card_univ,Fintype.card_fin,prod_pow,prod_mul_distrib] at he
  rw [prod_mul_distrib,box,card_product,Fintype.card_piFinset,Fintype.card_piFinset,Nat.cast_mul,
    Nat.cast_prod,Nat.cast_prod,mul_assoc]
  exact he

theorem pay_power {c : Fin h → ℝ} {E : Fin h → Sheet b → ℝ}
    (hp : ∀ j, (p j).Good b) (hw : ∀ i, Issue (p i) (P i) (E i) (c i))
    {F G : ℕ → ℂ} {B L M : ℝ} (hm : ∀ i ∈ range (b^h), ‖ft (b^h) F i‖ ≤ L)
    (h₂ : ((b^h:ℕ):ℝ)⁻¹ * ∑ x ∈ range (b^h), ‖F x‖^2 ≤ B)
    (hg : ∀ i ∈ range (b^h), ‖G i‖ ≤ M) :
    energy p b 2 F G ^ (7+1:ℕ) ≤
      B^7 * (L^2 * ((∏ j, (spanX (p j):ℝ)*c j)^8 * (M^2)^8)) * (1:ℝ)^8 := by
  rw [← parsevalFt (pow_pos (NeZero.pos b) _) F] at h₂
  have hh := size_control (by decide : 0 < 7) (fun i => ‖ft (b^h) F i‖^2)
    (fun _ => sq_nonneg _) h₂ (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hm i hi) 2)
    (sq_nonneg _)
  apply (pow_le_pow_left₀ (energy_nonneg ..)
    (full_fft hp (fun i => (hw i).good) (fun i => (hw i).nn) (fun i => (hw i).act)
      (fun i => (hw i).form) (fun i => (hw i).pay) F G hg) 8).trans
  rw [rp_index,mul_pow,mul_pow _ (M^2),one_pow,mul_one,← mul_assoc (B^7)]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem final_gain {k u : ℕ} (hb : 100 ≤ b) (hu : u ≤ h/20000) (hk : k ≤ 7) :
    let X := ((b^h:ℕ):ℝ)
    (X^(1/50000:ℝ))^k * (X^(-(243/1000:ℝ)))^2 *
      ((X^(1/50000:ℝ))^2)^(k+1) * ((b:ℝ)^(4847/10000:ℝ))^h * ((b:ℝ)^(k+1+1))^u ≤
      (exp (-(1/20000:ℝ)*h))^(k+1) := by
  intro X
  have hb' : (64:ℝ) ≤ b := by exact_mod_cast (show 64 ≤ b by omega)
  have hpos : 0 < (b:ℝ) := by linarith
  have hl : 4 ≤ log b := by
    have e := log_le_log (by norm_num : (0:ℝ)<64) hb'
    rw [show (64:ℝ)=2^6 by norm_num, log_pow] at e
    push_cast at e
    linarith only [e,log_two_gt_d9]
  have hu' : (u:ℝ) * 20000 ≤ h := by exact_mod_cast (show u*20000 ≤ h by omega)
  have hk' : (k:ℝ) ≤ 7 := by exact_mod_cast hk
  have hv : (k:ℝ)*h ≤ 7*h := mul_le_mul_of_nonneg_right hk' (by positivity)
  have hw : (k:ℝ)*u ≤ 7*u := mul_le_mul_of_nonneg_right hk' (by positivity)
  unfold X
  rw [Nat.cast_pow,← rpow_natCast_mul hpos.le,← rpow_natCast_mul hpos.le,
    ← rpow_mul_natCast hpos.le,← rpow_mul_natCast hpos.le,← rpow_mul_natCast hpos.le,
    ← rpow_mul_natCast hpos.le,← rpow_mul_natCast hpos.le, ← pow_mul,
    ← rpow_natCast (b:ℝ) ((k+1+1)*u),← rpow_add hpos,← rpow_add hpos,
    ← rpow_add hpos,← rpow_add hpos, rpow_def_of_pos hpos,← exp_nat_mul,exp_le_exp]
  push_cast
  have hv' := mul_le_mul_of_nonneg_right hv (by linarith : 0 ≤ log b)
  have hw' := mul_le_mul_of_nonneg_right hw (by linarith : 0 ≤ log b)
  have hu'' := mul_le_mul_of_nonneg_right hu' (by linarith : 0 ≤ log b)
  have hl' := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) h)
  linarith only [hv',hw',hu'',hl',hv,Nat.cast_nonneg (α:=ℝ) h]


theorem available_bound {B : ℝ} (hB : 0 < B) (hb : 100 ≤ b)
    (hp : ∀ j, (p j).Good b) (ha : ∀ j, Available (p j) b)
    (U : Finset (Fin h)) (hf : ∀ j, (p j).pin = true ↔ j ∈ U) (hu : U.card ≤ h/20000)
    {F G : ℕ → ℂ}
    (hm : ∀ i ∈ range (b^h), ‖ft (b^h) F i‖ ≤ ((b^h:ℕ):ℝ)^(-(243/1000:ℝ)))
    (h₂ : ((b^h:ℕ):ℝ)⁻¹ * ∑ x ∈ range (b^h), ‖F x‖^2 ≤ B * ((b^h:ℕ):ℝ)^(1/50000:ℝ))
    (hg : ∀ i ∈ range (b^h), ‖G i‖ ≤ B * ((b^h:ℕ):ℝ)^(1/50000:ℝ)) :
    output p b 2 F G ≤ (1+B)^3 * exp (-(1/20000:ℝ)*h) := by
  unfold Available at ha
  choose u E c hw using ha
  have hh := combine_prices (k:=7) hB (Nat.cast_nonneg (α:=ℝ) (box p).card) (exp_pos _).le
    (rpow_nonneg (Nat.cast_nonneg (α:=ℝ) (b^h)) (1/50000:ℝ))
    (pay_power hp hw hm h₂ hg)
    (by rw [one_pow,one_mul]; exact spent hw U hf) (final_gain hb hu (le_refl 7))
  rcases (Nat.cast_nonneg (α:=ℝ) (box p).card).eq_or_lt with he|he
  · rw [output,← he,inv_zero,zero_mul]
    positivity
  rw [output,inv_mul_le_iff₀ he]
  exact (pow_le_pow_iff_left₀ (energy_nonneg ..) (by positivity) (by decide : 8 ≠ 0)).mp hh

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Op Ribbon.Rig

variable {b : ℕ} [NeZero b] {ι : Type}

def spin (θ : ℝ) (x : ZMod b) := e (-(θ * x.val))

theorem phase_strip (θ : ℝ) (x y t : ZMod b)
    (h : x.val + (y+t).val = (x+t).val + y.val) :
    spin θ x * conj (spin θ (x+t)) * conj (spin θ y) * spin θ (y+t) = 1 := by
  have he : (x.val:ℝ) + (y+t).val = (↑(x+t).val:ℝ) + y.val := by exact_mod_cast h
  simp only [spin,e_conj',←e_add']
  rw [show -(θ*x.val) + - -(θ*(x+t).val) + - -(θ*y.val) + -(θ*(y+t).val) = 0 by
    linarith only [congrArg (θ * ·) he]]
  simp [e]

theorem turned (V : Finset ι) (f : ι → ℕ → ℂ) (θ : ℝ) (t x : ZMod b) :
    line (blade V (fun j => turn θ (f j))) t x =
      (spin θ x*conj (spin θ (x+t))) * line (blade V (fun j => fft (f j))) t x := by
  simp only [line,blade,turn,spin,map_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

variable {r : Rig} [NeZero r.p.b]

theorem no_spin (hr : r.Params) (V : Finset ι) (f : ι → ℕ → ℂ) (θ : ℝ) :
    boundFee r.p (blade V (fun j => turn θ (f j))) =
      boundFee r.p (blade V (fun j => fft (f j))) := by
  rw [bound_eq hr,bound_eq hr,volume,volume]
  refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases he : x.val + (y+t).val = (x+t).val + y.val
  · congr 1
    rw [couple,couple,turned,turned]
    apply congrArg Complex.re
    rw [map_mul,map_mul,starRingEnd_self_apply]
    have hh := phase_strip θ x y t he
    generalize line _ t x = a
    generalize line _ t y = d
    linear_combination (a * conj d) * hh
  simp [trueCost,realBill,he]

theorem orthogonal {i j : ℕ} (hi : i < b) (hj : j < b) :
    ∑ x : ZMod b, conj (χ i x) * χ j x = if j=i then (b:ℂ) else 0 := by
  rw [cyclic_sum,←dft_ortho (NeZero.pos b) hi hj]
  refine sum_congr rfl fun x hx => ?_
  rw [χ,χ,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hx),e_conj',mul_comm,
    mul_comm (i:ℝ),mul_comm (j:ℝ)]

theorem fft_clean (f : ℕ → ℂ) (x : ZMod b) :
    fft f x = ∑ i ∈ range b, conj (χ i x) * f i := by
  simp only [fft,χ,e_conj',tone,Int.cast_natCast]

theorem auto (f : ℕ → ℂ) (t : ZMod b) :
    ∑ x, fft f x * conj (fft f (x+t)) =
      (b:ℂ) * ∑ i ∈ range b, (↑(‖f i‖^2:ℝ):ℂ) * χ i t := by
  simp only [fft_clean,map_sum,map_mul,starRingEnd_self_apply,χ_add,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  have he (i : ℕ) (hi : i ∈ range b) :
      ∑ x : ZMod b, conj (χ i x) * f i * (χ j x * χ j t * conj (f j)) =
      (if j=i then (b:ℂ) else 0) * (f i * χ j t * conj (f j)) := by
    rw [←orthogonal (mem_range.mp hi) (mem_range.mp hj),sum_mul]
    refine sum_congr rfl fun x _ => ?_
    ring
  rw [sum_congr rfl he]
  simp only [ite_mul,zero_mul,sum_ite_eq,hj,↓reduceIte,Complex.ofReal_pow,←Complex.mul_conj']
  ring


def series (a : ℕ → ℝ) (t : ZMod b) :=
  ∑ i ∈ range b, (a i:ℂ) * χ i t

def tariffW (t : ZMod b) := (Ribbon.weight (min t.val (b-t.val)):ℝ)/20000000000

def hls (b : ℕ) [NeZero b] :=
  ∀ a : ℕ → ℝ, (∀ i, 0 ≤ a i) →
    ∑ t : ZMod b, tariffW t * ‖series a t‖^2 ≤ (b:ℝ)^(1/4:ℝ) * (size rp b a)^2

theorem auto_sum (V : Finset ι) (f : ι → ℕ → ℂ) (t : ZMod b) :
    ∑ x, line (blade V (fun j => fft (f j))) t x =
      (b:ℂ)*series (separated V f) t := by
  simp only [line,blade,series,separated]
  rw [sum_comm]
  simp only [auto,Complex.ofReal_sum,sum_mul,mul_sum]
  rw [sum_comm]

theorem local_est (hr : r.Params) (hl : hls r.p.b)
    (V : Finset ι) (f : ι → ℕ → ℂ) (θ : ℝ) :
    boundFee r.p (blade V (fun j => turn θ (f j))) ≤
    ratio r.p * (r.p.b:ℝ)^2 * ((r.p.b:ℝ)^(1/4:ℝ) *
      (size rp r.p.b (separated V f))^2) := by
  rw [no_spin hr]
  refine (certificate hr _ _).trans ?_
  have he := hl (separated V f) (sep_nn _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by unfold ratio; positivity))
  rw [mul_sum]
  refine sum_le_sum fun t _ => le_of_eq ?_
  rw [auto_sum,norm_mul,Complex.norm_natCast,mul_pow,limitFee,tariffW]
  ring

end

end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Real Op Ribbon.Rig

variable {r : Rig} [NeZero r.p.b]

theorem rational_rate {B C M : ℝ} (hb : 0 < B) (hc : 0 ≤ C)
    (h : (C * B^2)^40000 * B^5153 ≤ (100000000 * M^2)^40000) :
    C/100000000 * B^2 * B^(5153/40000:ℝ) ≤ M^2 := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ)<100000000),
    mul_comm (M^2)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 40000 ≠ 0)).mp
  rw [mul_pow,←rpow_mul_natCast hb.le,
    show (5153/40000:ℝ)*↑(40000:ℕ)=↑(5153:ℕ) by norm_num,rpow_natCast]
  exact h

theorem bright_cost (hr : r.Params) :
    ratio r.p * (r.p.b:ℝ)^2 * (r.p.b:ℝ)^(1/4:ℝ) ≤ freeCost r.p.b r.p.m ^2 := by
  have hb : 0 < (r.p.b:ℝ) := by exact_mod_cast NeZero.pos r.p.b
  have hh := hr.gains
  simp only [Mesh.gainsOk,Bool.and_eq_true,decide_eq_true_eq] at hh
  have h₀ := rational_rate (M:=r.p.m) hb (Nat.cast_nonneg r.p.C) (by exact_mod_cast hh.2.2)
  have he := mul_le_mul_of_nonneg_right h₀ (rpow_nonneg hb.le (4847/40000:ℝ))
  rw [mul_assoc (↑r.p.C/100000000*(r.p.b:ℝ)^2),← rpow_add hb] at he
  rw [freeCost,mul_pow,←rpow_mul_natCast hb.le,ratio]
  norm_num at he ⊢
  exact he

theorem bright_step (hr : r.Params) (hl : hls r.p.b) :
    stepPrice (fun U => boundFee r.p U) (freeCost r.p.b r.p.m) := by
  intro κ V θ f
  refine (local_est hr hl V f θ).trans ?_
  rw [←mul_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_right (bright_cost hr) (sq_nonneg _)

end
end DigitCover.Quartic

namespace DigitCover.Quartic
open Finset Ribbon
noncomputable section
open scoped ComplexConjugate

open Ribbon.Rig Real
variable {b h d : ℕ} {p : Board h}

def existsRig (b m : ℕ) := ∃ r : Rig, r.p.b=b ∧ r.p.m=m ∧ r.Params
def stock := ∀ b : ℕ, 101 ≤ b → b < 165 → Odd b → ∀ m : ℕ, m = b-2 ∨ m = b → existsRig b m
def sharp := ∀ b : ℕ, [NeZero b] → 101 ≤ b → b < 165 → Odd b → hls b

theorem is_available [NeZero b] (hx : stock) (hs : sharp) (hb : 101 ≤ b)
    (hc : b < 165) (ho : Odd b) (q : Site)
    (hq : q.pin ≠ true → legal b 2 q.s q.m) : Available q b := by
  by_cases ht : q.pin = true
  · exact pin_issue ht
  have he := hq ht
  unfold legal at he
  obtain ⟨r,hr,hm,ha⟩ := hx b hb hc ho q.m (by omega)
  subst b
  exact free_issue ht hm.symm ha (bright_step ha (hs _ hb hc ho))

theorem solve (hx : stock) (hs : sharp) (hd : (100 ≤ b ∧ d = 1) ∨ (101 ≤ b ∧ Odd b ∧ d = 2))
    {B : ℝ} (hB : 0 < B) (U : Finset (Fin h))
    (hf : ∀ j, (p j).pin = true ↔ j ∈ U)
    (hpin : ∀ j ∈ U, (p j).a < b ∧ (p j).a' < b)
    (hfree : ∀ j ∉ U, legal b d (p j).s (p j).m)
    (hu : U.card ≤ h/20000)
    {F G : ℕ → ℂ}
    (hm : ∀ i ∈ range (b^h), ‖ft (b^h) F i‖ ≤ ((b^h:ℕ):ℝ)^(-(243/1000:ℝ)))
    (h₂ : ((b^h:ℕ):ℝ)⁻¹ * ∑ x ∈ range (b^h), ‖F x‖^2 ≤ B * ((b^h:ℕ):ℝ)^(1/50000:ℝ))
    (hg : ∀ i ∈ range (b^h), ‖G i‖ ≤ B * ((b^h:ℕ):ℝ)^(1/50000:ℝ))
    (hd₂ : d = 2) (hc : b < 165) :
    output p b d F G ≤ (1+B)^3 * exp (-(1/20000:ℝ)*h) := by
  subst d
  obtain ⟨hb,ho,_⟩ := hd.resolve_left (by omega)
  haveI : NeZero b := ⟨by omega⟩
  have hp (j : Fin h) : (p j).Good b := by
    simp only [Site.Good,hf]
    split
    · exact hpin j ‹_›
    exact legal_half (by omega) (hfree j ‹_›)
  exact available_bound hB (by omega) hp
    (fun j => is_available hx hs hb hc ho (p j) (fun h => hfree j ((hf j).not.mp h)))
    U hf hu hm h₂ hg

end
end DigitCover.Quartic
