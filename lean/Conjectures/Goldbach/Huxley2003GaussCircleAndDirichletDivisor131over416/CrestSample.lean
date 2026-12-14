import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.CrestLoom

/-!
Continuous high-value estimate for the signed reciprocal pencil.
Both horizontal phases and the two lifted vertical coordinates are
rounded onto the same finite 4-grid. The reciprocal interpolation defect
is a rank-one numerator times a geometric denominator; its Pin norm is
uniform, including both cell endpoints. All three needed consequences
of tag equality are recorded, including horizontal spacing mod 1.
-/

/- LoomDiscrete -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

namespace Loom

variable {a : Loom} {x y : Ray} {i : ℕ} {c σ : ℝ}

variable {ι : Type*} {I : Finset ι} {J K : ℕ} {r B T : ℝ}
    {P : Finset Ray} {ξ : ι → ℕ} {κ : ι → Deck}

def sample (a : Loom) := range a.W ×ˢ a.net.P
def tag (ξ : ι → ℕ) (κ : ι → Deck) := fun y => (ξ y,κ y)
def pull (a : Loom) (ξ : ι → ℕ) (κ : ι → Deck) :=
  fun y x => tune a.grade (a.label (ξ y) x) (κ y)

def bill (I : Finset ι) (r : ℝ) (J K : ℕ) (T : ℝ) := I.card*level r J K+T

theorem level_pos (e : Cutoff a.area a.L (1/(a.S:ℝ)) r J K) : 0< level r J K := by
  have h := e.tall
  have hh := e.pieces
  unfold level height liftCost
  positivity

theorem bill_nn (e : Cutoff a.area a.L (1/(a.S:ℝ)) r J K) (I : Finset ι)
    (ht : 0≤ T) : 0≤ bill I r J K T := by
  have hh := level_pos e
  unfold bill
  positivity

theorem discrete (hb : ∀ x ∈ P,a.Box x) (h : Bow.Zoom a.M a.Z B)
    (e : Cutoff a.area a.L (1/(a.S:ℝ)) r J K)
    (hm : ∀ y ∈ I,tag ξ κ y ∈ a.sample)
    (ht : 0≤ T)
    (hc : (I.card:ℝ)^2 * repeats I a.sample (tag ξ κ) * a.rip B r J K ≤ T^4) :
    ColumnCap I P ξ (a.pull ξ κ) (bill I r J K T) := by
  intro w hw
  let L := level r J K
  let U := fun v : ℕ × Deck => a.turn P v.1 (w v.1) v.2
  let V := fun v => atHeight L (U v)
  let F := fun y => ‖U (tag ξ κ y)‖
  let G := fun y => if L≤ F y then F y else 0
  have hn (v) (_ : v ∈ a.sample) : 0≤ V v := by unfold V atHeight; split <;> positivity
  have h1 (y) (_ : y ∈ I) : (G y)^4 ≤ V (tag ξ κ y) := by
    unfold G V atHeight F
    split <;> simp
  have h2 := sampling_4 hm h1 hn
  have h3 : ∑ v ∈ a.sample,V v ≤ a.rip B r J K := by
    rw [sample,sum_product]
    exact rip_bound hb h e hw
  have h4 : ∑ y ∈ I,G y ≤ T :=
    le_of_pow_le_pow_left₀ (by decide : 4≠(0:ℕ)) ht
      (h2.trans ((mul_le_mul_of_nonneg_left h3 (by unfold repeats;positivity)).trans hc))
  have h5 (y) (_ : y ∈ I) : ‖∑ x ∈ P,a.pull ξ κ y x*w (ξ y) x‖ ≤ L+G y := by
    have he : (∑ x ∈ P,a.pull ξ κ y x*w (ξ y) x) = U (tag ξ κ y) := by
      refine sum_congr rfl fun x _ => ?_
      exact mul_comm _ _
    rw [he]
    change F y ≤ L+G y
    have hp : 0< L := level_pos e
    unfold G
    split <;> linarith
  refine (sum_le_sum h5).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl h4


end Loom

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LoomSurf2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

namespace Loom

variable {a : Loom} {x y : Ray} {i : ℕ} {c σ : ℝ}
variable {ι : Type*} {I : Finset ι} {J K : ℕ} {r B T : ℝ}
    {P : Finset Ray} {ξ : ι → ℕ} {κ : ι → Deck} {u v d t : ι → ℝ}

def cell (a : Loom) (c : ℝ) := min (a.W-1) ⌊a.W*c⌋₊
def part (a : Loom) (c : ℝ) := a.W*c-a.cell c
def coeff (a : Loom) (d : ℝ) := d/(64*a.Z)
def lump (a : Loom) (u v d t : ℝ) :=
  ((gridIndex (tile a.grade 0) u,gridIndex (tile a.grade 1) v),
    gridIndex (tile a.grade 2) (a.coeff d), gridIndex (tile a.grade 3) (-a.coeff d*t))
def encode (a : Loom) (u v d t : ι → ℝ) : ι → Deck :=
  fun j => a.lump (u j) (v j) (d j) (t j)
def graph (a : Loom) (i : ℕ) (t : ℝ) := (i+t:ℝ)/a.W

theorem cell_mem (a : Loom) (c : ℝ) : a.cell c ∈ range a.W := by
  have h := a.gridCount
  rw [mem_range,cell]
  omega

theorem part_mem (a : Loom) (h1 : 0≤ c) (h2 : c≤ 1) : 0≤ a.part c ∧ a.part c≤ 1 := by
  have hh := a.gridCount
  have h3 : (a.cell c:ℝ)≤ a.W*c :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  have h4 : a.W*c≤ a.cell c+1 := by
    rw [cell]
    rcases min_choice (a.W-1) ⌊a.W*c⌋₊ with h|h
    · rw [h,Nat.cast_sub hh,Nat.cast_one,sub_add_cancel]
      exact mul_le_of_le_one_right (by positivity) h2
    rw [h]
    exact (Nat.lt_floor_add_one _).le
  exact ⟨sub_nonneg.mpr h3,by rw [part];linarith only [h4]⟩

theorem recover (a : Loom) (c : ℝ) : a.graph (a.cell c) (a.part c)=c := by
  have := a.hw
  rw [graph,part,add_sub_cancel, mul_div_cancel_left₀ _ (show (a.W:ℝ)≠0 by positivity)]

theorem graph_mem (hi : i ∈ range a.W) {s : ℝ} (h1 : 0≤ s) (h2 : s≤ 1) :
    0≤ a.graph i s ∧ a.graph i s≤ 1 := by
  have hh := a.hw
  rw [graph]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  exact (add_le_add le_rfl h2).trans
    (by exact_mod_cast (show i+1≤ a.W from mem_range.mp hi))

theorem tile_pos (a : Loom) (k) : 1≤ tile a.grade k := Nat.mul_pos (by decide) (a.grid_pos k)

theorem encoded (a : Loom) (ξ : ι → ℕ) (u v d t : ι → ℝ) {j : ι}
    (h : ξ j ∈ range a.W) : tag ξ (a.encode u v d t) j ∈ a.sample := by
  refine mem_product.mpr ⟨h,mem_product.mpr ⟨mem_product.mpr ⟨?_,?_⟩,mem_product.mpr ⟨?_,?_⟩⟩⟩
  all_goals exact mem_range.mpr (gridIndex_bound (a.tile_pos _) _).1

structure Surf (a : Loom) (I : Finset ι) (P : Finset Ray) (ξ : ι → ℕ)
    (d t : ι → ℝ) : Prop where
  bounds : ∀ x ∈ P,a.Box x
  fine : 16≤ a.S
  pos : ∀ j ∈ I,0≤ d j
  depth : ∀ j ∈ I,d j≤ a.Z
  within : ∀ j ∈ I,ξ j ∈ range a.W
  run : ∀ j ∈ I,0≤ t j ∧ t j≤ 1

theorem short_rank {D E : ℝ} {m : ι → ℝ} {n : ℕ → Ray → ℝ}
    (hξ : ∀ j ∈ I,ξ j ∈ range a.W)
    (hd : 0≤ D) (he : 0< E)
    (hm : ∀ j ∈ I,|m j|≤ D)
    (hn : ∀ i ∈ range a.W,∀ x ∈ P,|n i x|≤ E) :
    Pin I P ξ (fun j x => ((m j*n (ξ j) x:ℝ):ℂ)) (D*E) := by
  let n' := fun i x => if i ∈ range a.W then n i x else 0
  have hh (i) (x) (hx : x ∈ P) : |n' i x|≤ E := by
    unfold n'
    split
    · exact hn i ‹_› x hx
    simpa only [abs_zero] using he.le
  refine (Pin.real_rank (ξ:=ξ) m n' hd he hm hh).congr ?_
  intro j hj x _
  simp only [n',ite_eq_left (hξ j hj)]

theorem residue_pin (s : Surf a I P ξ d t) (k : Fin 4) (u : ι → ℝ) :
    Pin I P ξ (fun j x =>
      ((gridResid (tile a.grade k) (u j)*axis k (a.label (ξ j) x):ℝ):ℂ)) 1 := by
  have hp : (0:ℝ)< tile a.grade k := by exact_mod_cast a.tile_pos k
  have h1 (i) (hi : i ∈ range a.W) (x) (hx : x ∈ P) :
      |axis k (a.label i x)|≤(tile a.grade k:ℝ) := by
    change |(a.label i x k:ℝ)|≤_
    rw [←Int.cast_abs,←Nat.cast_natAbs,Nat.cast_le,tile]
    have h := (s.bounds x hx).inside hi k
    omega
  refine (short_rank s.within (by positivity : 0≤ 1/(tile a.grade k:ℝ)) hp
    (fun j _ => (gridIndex_bound (a.tile_pos k) (u j)).2) h1).mono ?_
  rw [div_mul_cancel₀ _ hp.ne']


end Loom

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LoomRem -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

namespace Loom

variable {a : Loom} {x y : Ray} {i : ℕ} {c σ : ℝ}
variable {ι : Type*} {I : Finset ι} {J K : ℕ} {r B T : ℝ}
    {P : Finset Ray} {ξ : ι → ℕ} {κ : ι → Deck} {u v d t : ι → ℝ}

def rem (a : Loom) (k : Fin 4) (u : ℝ) (y : Code) :=
  gridResid (tile a.grade k) u*axis k y
def rounding (a : Loom) (u v d t : ℝ) (y : Code) :=
  a.rem 0 u y+a.rem 1 v y+
    (a.rem 2 (a.coeff d) y+a.rem 3 (-a.coeff d*t) y)
def liftPhase (a : Loom) (d t : ℝ) (y : Code) :=
  a.coeff d*axis 2 y+(-a.coeff d*t)*axis 3 y

theorem rounded (a : Loom) (u v d t : ℝ) (y : Code) :
    tune a.grade y (a.lump u v d t)*e (a.rounding u v d t y) =
      hRay u v (doublet y 0 1)*e (a.liftPhase d t y) := by
  have hh : e (a.liftPhase d t y)= hRay (a.coeff d) (-a.coeff d*t) (doublet y 2 3) := by
    change e (a.coeff d*(y 2:ℝ)+(-a.coeff d*t)*(y 3:ℝ)) =
      e ((y 2:ℝ)*a.coeff d+(y 3:ℝ)*(-a.coeff d*t))
    congr 1;ring
  rw [hh,←horizontal_fract,←horizontal_fract (doublet y 2 3)]
  simp only [tune,hRay,doublet,lump,rounding,rem,axis,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk,gridResid,←e_add]
  congr 1
  ring

theorem rounded_pin (s : Surf a I P ξ d t) (u v : ι → ℝ) :
    Pin I P ξ (fun j x => ((a.rounding (u j) (v j) (d j) (t j) (a.label (ξ j) x)):ℂ)) 4 := by
  have h1 := (residue_pin s 0 u).add (residue_pin s 1 v)
  have h2 := (residue_pin s 2 (fun j => a.coeff (d j))).add
    (residue_pin s 3 (fun j => -a.coeff (d j)*t j))
  refine ((h1.add h2).mono (by norm_num : (1:ℝ)+1+(1+1)≤ 4)).congr ?_
  intro j _ x _
  simp only [Pi.add_apply,Complex.ofReal_add,rounding,rem]

def debt (a : Loom) (i : ℕ) (d t : ℝ) (x : Ray) :=
  a.coeff d*(a.Z*a.phase (a.left i) x-axis 2 (a.label i x))+
    (-a.coeff d*t)*(a.Z*a.fall i x-axis 3 (a.label i x))

theorem debt_eq (a : Loom) (i : ℕ) (d t : ℝ) (x : Ray) :
    a.liftPhase d t (a.label i x)+a.debt i d t x =
      (d/64)*(a.phase (a.left i) x-t*a.fall i x) := by
  have hh := a.hz
  unfold liftPhase debt coeff
  field_simp;ring

theorem coeff_bound (a : Loom) {d : ℝ} (h1 : 0≤ d) (h2 : d≤ a.Z) :
    |a.coeff d|≤ 1/64 := by
  have := a.hz
  rw [coeff,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  linarith only [h2]

theorem coeff_bound' (a : Loom) {d t : ℝ} (h1 : 0≤ d) (h2 : d≤ a.Z) (ht : 0≤ t ∧ t≤ 1) :
    |-a.coeff d*t|≤ 1/64 := by
  rw [abs_mul,abs_neg,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans (a.coeff_bound h1 h2)

theorem debt_pin (s : Surf a I P ξ d t) :
    Pin I P ξ (fun j x => (a.debt (ξ j) (d j) (t j) x:ℂ)) 1 := by
  have h1 := short_rank (m:=fun j => a.coeff (d j))
    (n:=fun i x => a.Z*a.phase (a.left i) x-axis 2 (a.label i x)) s.within
    (by norm_num : (0:ℝ)≤ 1/64) (by norm_num : (0:ℝ)< 2)
    (fun j hj => a.coeff_bound (s.pos j hj) (s.depth j hj))
    (fun _ hi _ hx => round_left (s.bounds _ hx) hi)
  have h2 := short_rank (m:=fun j => -a.coeff (d j)*t j)
    (n:=fun i x => a.Z*a.fall i x-axis 3 (a.label i x)) s.within
    (by norm_num : (0:ℝ)≤ 1/64) (by norm_num : (0:ℝ)< 2)
    (fun j hj => a.coeff_bound' (s.pos j hj) (s.depth j hj) (s.run j hj)) (by
      intro i hi x hx
      change |a.Z*a.fall i x-(((a.slip i x:ℕ):ℤ):ℝ)|≤ 2
      rw [Int.cast_natCast]
      have hp := (s.bounds _ hx).slip_range hi
      exact abs_le.mpr ⟨by linarith only [hp],by linarith only [hp]⟩)
  refine ((h1.add h2).mono (by norm_num : 1/64*2+1/64*2≤(1:ℝ))).congr ?_
  intro j _ x _
  simp only [Pi.add_apply,Complex.ofReal_add,debt]


end Loom

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LoomBend2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

namespace Loom

variable {a : Loom} {x y : Ray} {i : ℕ} {c σ : ℝ}
variable {ι : Type*} {I : Finset ι} {J K : ℕ} {r B T : ℝ}
    {P : Finset Ray} {ξ : ι → ℕ} {κ : ι → Deck} {u v d t : ι → ℝ}

def weight (a : Loom) (d t : ℝ) := -(d/64)*t*(1-t)*a.α^2
def gain (a : Loom) (i : ℕ) (x : Ray) := a.slope (a.left i) x^2*a.phase (a.right i) x
def slipRate (a : Loom) (i : ℕ) (t : ℝ) (x : Ray) := -t*a.α*a.slope (a.left i) x
def curvature (a : Loom) (i : ℕ) (d t : ℝ) (x : Ray) :=
  a.weight d t*a.gain i x*(1-a.slipRate i t x)⁻¹

theorem Box.dilation (b : a.Box x) (hi : i ∈ range a.W)
    {t : ℝ} (ht : 0≤ t ∧ t≤ 1) :
    a.phase (a.graph i t) x*(1+t*a.α*a.slope (a.left i) x)=a.phase (a.left i) x := by
  obtain ⟨h1,h2,_,_⟩ := a.endpoints hi
  obtain ⟨h3,h4⟩ := graph_mem hi ht.1 ht.2
  have he : a.wide (a.graph i t) x=a.wide (a.left i) x+t*a.α*a.high x := by
    have hw := a.hw
    have hm := a.hm
    have hl := a.hl
    unfold wide left graph baseLine α high
    field_simp;ring
  apply mul_right_cancel₀ (b.pos h1 h2).ne'
  rw [mul_assoc,show (1+t*a.α*a.slope (a.left i) x)*a.wide (a.left i) x =
    a.wide (a.graph i t) x by rw [he,b.line h1 h2];ring,b.combine h1 h2,b.combine h3 h4]

theorem Box.interpolate (b : a.Box x) (hi : i ∈ range a.W)
    {t : ℝ} (ht : 0≤ t ∧ t≤ 1) (d : ℝ) :
    (d/64)*(a.phase (a.left i) x-t*a.fall i x)+a.curvature i d t x =
      d*tilt a.M a.L (a.graph i t) x := by
  obtain ⟨h1,h2,_,_⟩ := a.endpoints hi
  have ht0 := ht.1
  have hs := (b.angle h1 h2).1
  have ha := a.positive
  have hh : 0< 1+t*a.α*a.slope (a.left i) x := by positivity
  rw [show d*tilt a.M a.L (a.graph i t) x=(d/64)*a.phase (a.graph i t) x by rw [phase];ring]
  apply mul_right_cancel₀ hh.ne'
  rw [mul_assoc (d/64),b.dilation hi ht,curvature,slipRate,weight,gain,
    show 1- -t*a.α*a.slope (a.left i) x=1+t*a.α*a.slope (a.left i) x by ring, add_mul,mul_assoc _ (1+t*a.α*a.slope (a.left i) x)⁻¹ (1+t*a.α*a.slope (a.left i) x),inv_mul_cancel₀ hh.ne',
    b.falling hi,←b.advance_div hi]
  ring

theorem surf_weight (s : Surf a I P ξ d t) (j) (hj : j ∈ I) :
    |a.weight (d j) (t j)|≤ 1/64 := by
  obtain ⟨h1,h2⟩ := s.run j hj
  have hd := s.pos j hj
  have ha := a.positive
  rw [weight,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg (show 0≤ d j/64 by positivity),
    abs_of_nonneg h1,abs_of_nonneg (sub_nonneg.mpr h2),abs_of_nonneg (sq_nonneg _)]
  have hh : d j*a.α^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (s.depth j hj) (sq_nonneg _)).trans
      (by linarith only [mul_le_mul_of_nonneg_right a.load_hi ha.le,a.light])
  have h3 : d j/64*t j*(1-t j) ≤ d j/64 :=
    (mul_le_of_le_one_right (by positivity) (by linarith only [h1])).trans
      (mul_le_of_le_one_right (by positivity) h2)
  linarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg a.α),hh]

theorem gain_le (hi : i ∈ range a.W) (b : a.Box x) : |a.gain i x| ≤ 512 := by
  obtain ⟨h1,h2,h3,h4⟩ := a.endpoints hi
  obtain ⟨h5,h6⟩ := b.angle h1 h2
  obtain ⟨h7,h8⟩ := b.norm_phase h3 h4
  rw [gain,abs_of_nonneg (by positivity)]
  exact (mul_le_mul (pow_le_pow_left₀ h5 h6 2) h8 h7 (by positivity)).trans_eq (by norm_num)

theorem surf_inverse (s : Surf a I P ξ d t) :
    Pin I P ξ (fun j x => ((1-a.slipRate (ξ j) (t j) x:ℝ):ℂ)⁻¹) 2 := by
  let m := fun j => -t j*a.α
  let n := fun i => a.slope (a.left i)
  have h1 (j) (hj : j ∈ I) : |m j|≤ a.α := by
    rw [show m j= -t j*a.α from rfl,abs_mul,abs_neg,abs_of_nonneg (s.run j hj).1,
      abs_of_pos a.positive]
    exact mul_le_of_le_one_left a.positive.le (s.run j hj).2
  have h2 (i) (hi : i ∈ range a.W) (x) (hx : x ∈ P) : |n i x| ≤ 8 := by
    obtain ⟨h1,h2,_,_⟩ := a.endpoints hi
    obtain ⟨h3,h4⟩ := (s.bounds x hx).angle h1 h2
    rw [show n i x=a.slope (a.left i) x from rfl,abs_of_nonneg h3]
    exact h4
  have h3 : a.α*8≤ 1/2 := by
    have hh : (16:ℝ)≤ a.S := by exact_mod_cast s.fine
    linarith only [mul_le_mul_of_nonneg_right hh a.positive.le,a.light]
  have h4 := (short_rank s.within a.positive.le (by norm_num) h1 h2).mono h3
  have h5 := h4.geometric (fun j hj x hx => by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (h1 j hj) (h2 _ (s.within j hj) _ hx)
      (abs_nonneg _) a.positive.le).trans h3)
  refine h5.congr ?_
  intro j _ x _
  simp only [slipRate,n,m,Complex.ofReal_sub,Complex.ofReal_one]

theorem curvature_pin (s : Surf a I P ξ d t) :
    Pin I P ξ (fun j x => (a.curvature (ξ j) (d j) (t j) x:ℂ)) 16 := by
  have h1 := short_rank (m:=fun j => a.weight (d j) (t j)) (n:=a.gain) s.within
    (by norm_num) (by norm_num) (surf_weight s) (fun i hi x hx => gain_le hi (s.bounds _ hx))
  refine ((h1.mul (surf_inverse s)).mono (by norm_num : 1/64*512*2≤(16:ℝ))).congr ?_
  intro j _ x _
  simp only [Pi.mul_apply,curvature,Complex.ofReal_mul,Complex.ofReal_inv]


end Loom

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LoomColumn3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

namespace Loom

variable {a : Loom} {x y : Ray} {i : ℕ} {c σ : ℝ}
variable {ι : Type*} {I : Finset ι} {J K : ℕ} {r B T : ℝ}
    {P : Finset Ray} {ξ : ι → ℕ} {κ : ι → Deck} {u v d t : ι → ℝ}

def fringe (a : Loom) (i : ℕ) (u v d t : ℝ) (x : Ray) :=
  a.rounding u v d t (a.label i x)+a.debt i d t x+a.curvature i d t x

theorem fringe_pin (s : Surf a I P ξ d t) (u v : ι → ℝ) :
    Pin I P ξ (fun j x => e (a.fringe (ξ j) (u j) (v j) (d j) (t j) x)) (Real.exp 168) := by
  have h := ((rounded_pin s u v).add (debt_pin s)).add (curvature_pin s)
  have h1 : Pin I P ξ (fun j x => (a.fringe (ξ j) (u j) (v j) (d j) (t j) x:ℂ)) 21 := by
    refine (h.mono (by norm_num : 4+1+16≤(21:ℝ))).congr ?_
    intro j _ x _
    simp only [Pi.add_apply,fringe,Complex.ofReal_add]
  simpa only [show (8:ℝ)*21=168 by norm_num] using h1.phased

theorem fringe_eq (s : Surf a I P ξ d t) (u v : ι → ℝ) {j : ι} (hj : j ∈ I)
    (hx : x ∈ P) :
    a.pull ξ (a.encode u v d t) j x*e (a.fringe (ξ j) (u j) (v j) (d j) (t j) x) =
    e (d j*tilt a.M a.L (a.graph (ξ j) (t j)) x)*hRay (u j) (v j) x := by
  rw [pull,encode,fringe,e_add,e_add,←mul_assoc,←mul_assoc,rounded]
  rw [mul_assoc,mul_assoc,←e_add,←e_add,←add_assoc,debt_eq,
    (s.bounds _ hx).interpolate (s.within _ hj) (s.run _ hj)]
  exact mul_comm _ _

theorem move_column {f g : ι → Ray → ℂ} (h : ColumnCap I P ξ f T)
    (he : ∀ j ∈ I,∀ x ∈ P, f j x=g j x) : ColumnCap I P ξ g T := by
  intro b hb
  refine le_trans (le_of_eq ?_) (h b hb)
  refine sum_congr rfl fun j hj => congrArg (fun z : ℂ => ‖z‖) (sum_congr rfl fun x hx => ?_)
  exact congrArg (fun z => z*b (ξ j) x) (he j hj x hx).symm

theorem columns (s : Surf a I P ξ d t) (hT : 0≤ T)
    (h : ColumnCap I P ξ (a.pull ξ (a.encode u v d t)) T) :
    ColumnCap I P ξ (fun j x => e (d j*tilt a.M a.L (a.graph (ξ j) (t j)) x)*hRay (u j) (v j) x)
      (T*Real.exp 168) := by
  refine move_column ((fringe_pin s u v).2 _ _ hT h) ?_
  intro j hj x hx
  exact fringe_eq s u v hj hx

def block (a : Loom) (c : ι → ℝ) := fun j => a.cell (c j)
def run (a : Loom) (c : ι → ℝ) := fun j => a.part (c j)
def stamp (a : Loom) (c d u v : ι → ℝ) := tag (a.block c) (a.encode u v d (a.run c))

structure Values (a : Loom) (I : Finset ι) (P : Finset Ray) (c d : ι → ℝ) : Prop where
  box : ∀ x ∈ P,a.Box x
  deep : 16≤ a.S
  pos : ∀ j ∈ I,0≤ d j
  upper : ∀ j ∈ I,d j≤ a.Z
  range' : ∀ j ∈ I,0≤ c j ∧ c j≤ 1

variable {f : ι → ℝ}

theorem Values.surf (v : Values a I P f d) : Surf a I P (a.block f) d (a.run f) :=
  ⟨v.box,v.deep,v.pos,v.upper,fun _ _ => a.cell_mem _,
    fun _ hj => a.part_mem (v.range' _ hj).1 (v.range' _ hj).2⟩

theorem Values.columns (v' : Values a I P f d) (hT : 0≤ T)
    (h : ColumnCap I P (a.block f) (a.pull (a.block f) (a.encode u v d (a.run f))) T) :
    ColumnCap I P (a.block f) (fun j x =>
        e (d j*tilt a.M a.L (f j) x)*hRay (u j) (v j) x) (T*Real.exp 168) := by
  simpa only [block,run,recover] using Crest.Loom.columns v'.surf hT h

theorem Values.pencil (v' : Values a I P f d) (h : Bow.Zoom a.M a.Z B)
    (e' : Cutoff a.area a.L (1/(a.S:ℝ)) r J K) (ht : 0≤ T)
    (hc : (I.card:ℝ)^2 * repeats I a.sample (a.stamp f d u v) * a.rip B r J K ≤ T^4) :
    ColumnCap I P (a.block f)
      (fun j x => e (d j*tilt a.M a.L (f j) x)*hRay (u j) (v j) x)
      (bill I r J K T*Real.exp 168) := by
  apply v'.columns (bill_nn e' I ht)
  exact discrete v'.box h e' (fun _ _ => a.encoded _ _ _ _ _ (a.cell_mem _)) ht hc


end Loom

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LoomGap -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

namespace Loom

variable {a : Loom} {x y : Ray} {i : ℕ} {c σ : ℝ}
variable {ι : Type*} {I : Finset ι} {J K : ℕ} {r B T : ℝ}
    {P : Finset Ray} {ξ : ι → ℕ} {κ : ι → Deck} {u v d t : ι → ℝ}

variable {f : ι → ℝ} {j k : ι}

theorem grid_equal {q : ℕ} {u v : ℝ} (hq : 1≤ q) (h : gridIndex q u=gridIndex q v) :
    ∃ n : ℤ, |u-v-n|≤ 2/(q:ℝ) := by
  refine ⟨⌊u⌋-⌊v⌋,?_⟩
  have he : u-v-((⌊u⌋-⌊v⌋:ℤ):ℝ)=gridResid q u-gridResid q v := by
    unfold gridResid Int.fract
    rw [h,Int.cast_sub]
    ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (gridIndex_bound hq _).2
    (gridIndex_bound hq _).2).trans_eq (by ring))

theorem grid_nowrap {q : ℕ} {u v : ℝ} (hq : 32≤ q) (h : gridIndex q u=gridIndex q v)
    (hu : |u|≤ 1/64) (hv : |v|≤ 1/64) : |u-v|≤ 2/(q:ℝ) := by
  obtain ⟨n,hn⟩ := grid_equal (by omega) h
  have hq' : (32:ℝ)≤ q := by exact_mod_cast hq
  have ht : 2/(q:ℝ)≤ 1/16 := by rw [div_le_iff₀ (by positivity)];linarith only [hq']
  have h1 : |(n:ℝ)|< 1 := by
    rw [abs_le] at hu hv hn
    rw [abs_lt]
    constructor <;> linarith only [hu,hv,hn,ht]
  have h0 : n=0 := by
    by_contra hne
    exact h1.not_ge (by exact_mod_cast Int.one_le_abs hne)
  simpa only [h0,Int.cast_zero,sub_zero] using hn

theorem tile_min (a : Loom) (k) : 32≤ tile a.grade k := by
  exact Nat.le_mul_of_pos_right _ (a.grid_pos k)

theorem horizontal_gap (he : a.stamp f d u v j=a.stamp f d u v k) :
    ∃ n : ℤ, |u j-u k-n|≤ 1/(a.M:ℝ) := by
  have h : gridIndex (32*(2*a.M)) (u j)=gridIndex (32*(2*a.M)) (u k) :=
    congrArg (fun r : ℕ × Deck => r.2.1.1) he
  obtain ⟨n,hn⟩ := grid_equal (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) a.full)) h
  have := a.hm
  refine ⟨n,hn.trans ?_⟩
  push_cast
  field_simp
  norm_num

theorem Values.depth_gap (s : Values a I P f d) (hj : j ∈ I) (hk : k ∈ I)
    (he : a.stamp f d u v j=a.stamp f d u v k) : |d j-d k|≤ 1 := by
  have h : gridIndex (tile a.grade 2) (a.coeff (d j)) =
      gridIndex (tile a.grade 2) (a.coeff (d k)) :=
    congrArg (fun r : ℕ × Deck => r.2.2.1) he
  have hh := grid_nowrap (a.tile_min 2) h
    (a.coeff_bound (s.pos _ hj) (s.upper _ hj)) (a.coeff_bound (s.pos _ hk) (s.upper _ hk))
  have := a.hz
  rw [coeff,coeff,←sub_div,abs_div,abs_of_pos (show 0< 64*(a.Z:ℝ) by positivity),
    show tile a.grade 2=32*(32*a.Z) from rfl] at hh
  push_cast at hh
  field_simp at hh
  linarith only [hh]

theorem Values.part_gap (s : Values a I P f d) (hj : j ∈ I) (hk : k ∈ I)
    (he : a.stamp f d u v j=a.stamp f d u v k) :
    |d j*a.run f j-d k*a.run f k|≤ a.S := by
  have h : gridIndex (tile a.grade 3) (-a.coeff (d j)*a.run f j) =
      gridIndex (tile a.grade 3) (-a.coeff (d k)*a.run f k) :=
    congrArg (fun r : ℕ × Deck => r.2.2.2) he
  have hh := grid_nowrap (a.tile_min 3) h
    (a.coeff_bound' (s.pos _ hj) (s.upper _ hj) (s.surf.run _ hj))
    (a.coeff_bound' (s.pos _ hk) (s.upper _ hk) (s.surf.run _ hk))
  have hu := a.hz
  have hs := a.hs
  have he' : -a.coeff (d j)*a.run f j - -a.coeff (d k)*a.run f k =
      -((d j*a.run f j-d k*a.run f k)/(64*a.Z)) := by unfold coeff;ring
  rw [he',abs_neg,abs_div,abs_of_pos (show 0< 64*(a.Z:ℝ) by positivity),
    show tile a.grade 3=32*(10^4*a.S) from rfl] at hh
  push_cast at hh
  field_simp at hh
  have ha : (a.Z:ℝ)≤(a.S:ℝ)^2 := by exact_mod_cast a.gradual
  apply le_of_mul_le_mul_right _ (show (0:ℝ)< a.S by positivity)
  linarith only [hh,ha,sq_nonneg (a.S:ℝ)]

theorem Values.slope_gap (s : Values a I P f d) (hj : j ∈ I) (hk : k ∈ I)
    (he : a.stamp f d u v j=a.stamp f d u v k) :
    d j*a.W*|f j-f k|≤ 2*a.S := by
  have h : a.cell (f j)=a.cell (f k) := congrArg Prod.fst he
  have h1 : a.run f j-a.run f k=a.W*(f j-f k) := by unfold run part;rw [h]; ring
  have h2 : |(d j-d k)*a.run f k|≤ 1 := by
    rw [abs_mul,abs_of_nonneg (s.surf.run _ hk).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (s.surf.run _ hk).2).trans
      (s.depth_gap hj hk he)
  have h3 := s.part_gap hj hk he
  rw [←abs_of_nonneg (mul_nonneg (s.pos j hj) (Nat.cast_nonneg _)),←abs_mul,
    mul_assoc,←h1,abs_le]
  rw [abs_le] at h2 h3
  constructor <;> linarith only [h2,h3,a.hs]


end Loom

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
