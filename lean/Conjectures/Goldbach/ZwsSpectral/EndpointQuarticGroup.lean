import Conjectures.Goldbach.ZwsSpectral.EndpointBounds
import Conjectures.Goldbach.ZwsSpectral.CubatureTriangleGroup

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- EndpointQuartic.lean
section
noncomputable section
namespace SpectralChen.Endpoint.Upper
open Wave

def hermite (r : ℝ) :=
  247662914519497612175/480390988603711731909*r +
  1692002418820250442550000/17461091523438179460851029*r^2 -
  1377797981604410000000000/52383274570314538382553087*r^3 +
  199571592500000000000000/52383274570314538382553087*r^4

def factor (z : ℝ) :=
  169092407599375000000/1441172965811135195727 +
  12868193323152109375000000/157149823710943615147659261*z +
  29218528464453125000000000/1414348413398492536328933349*z^2 +
  7795765332031250000000000/4243045240195477608986800047*z^3

theorem contact (z : ℝ) :
    hermite (limitRatio*z + z^2*(5/6)) - (z + z^2*(5/6)) =
    z * (z-1/4)^2 * (z-7/10)^2 * factor z := by
  unfold hermite factor limitRatio c
  ring

def quartic (A B : ℝ) :=
  B * (515544464 * A^3 + B * (96901298 * A^2 + B * (-26302249 * A + 3809835 * B)))

theorem majorant {r : ℝ} (hr : 0 ≤ r) :
    1000000000 * penalty limitRatio r ≤ quartic 1 r := by
  have h₁ : penalty limitRatio r ≤ hermite r := by
    apply sub_nonneg.mp
    have he := contact (response limitRatio r)
    rw [response_eq limitRatio_ge hr] at he
    have hp := response_nonneg limitRatio_ge hr
    rw [penalty,he]
    unfold factor
    positivity
  refine (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 1000000000)).trans ?_
  unfold hermite quartic
  linarith only [hr,sq_nonneg r,pow_nonneg hr 3,pow_nonneg hr 4]

theorem charge_bound {A B : ℝ} (ha : 0 < A) (hb : 0 ≤ B) :
    1000000000 * charge limitRatio A B * A^2 ≤ quartic A B := by
  have he := mul_le_mul_of_nonneg_right (majorant (div_nonneg hb ha.le)) (pow_nonneg ha.le 4)
  rw [charge,max_eq_left (div_nonneg hb ha.le)]
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · ring
  · unfold quartic
    field_simp

end SpectralChen.Endpoint.Upper
end
end

-- CubatureFormEval.lean
section
noncomputable section
namespace SpectralChen.Endpoint.Upper
open Cubature Finset

def Lin.atPoint (p : Lin) (l : Corner → ℝ) :=
  p.x * l 0 + p.y * l 1 + p.z * l 2

def sumTri (n : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1-i), f i j

def atom (n : ℕ) (l : Corner → ℝ) (i j : ℕ) := (l 0)^i * (l 1)^j * (l 2)^(n-(i+j))

def eval (n : ℕ) (p : Form) (l : Corner → ℝ) :=
  sumTri n (fun i j => p i j * atom n l i j)

theorem sumTri_add (n : ℕ) (f g : ℕ → ℕ → ℝ) :
    sumTri n (fun i j => f i j + g i j) = sumTri n f + sumTri n g := by
  simp only [sumTri,sum_add_distrib]

theorem sumTri_mul (n : ℕ) (a : ℝ) (f : ℕ → ℕ → ℝ) :
    sumTri n (fun i j => a * f i j) = a * sumTri n f := by
  simp only [sumTri,Finset.mul_sum]

private theorem shift_x (n : ℕ) (f : ℕ → ℕ → ℝ) :
    sumTri (n+1) (fun i j => if i = 0 then 0 else f (i-1) j) = sumTri n f := by
  rw [sumTri, sum_range_succ']
  simp [sumTri]

private theorem shift_y (n : ℕ) (f : ℕ → ℕ → ℝ) :
    sumTri (n+1) (fun i j => if j = 0 then 0 else f i (j-1)) = sumTri n f := by
  rw [sumTri, sum_range_succ]
  simp only [Nat.add_sub_cancel_left, sum_range_one,ite_true,add_zero]
  refine sum_congr rfl fun i hi => ?_
  have h : n+1+1-i = n+1-i+1 := by have := mem_range.mp hi; omega
  rw [h,sum_range_succ']
  simp

private theorem shift_z (n : ℕ) (f : ℕ → ℕ → ℝ) :
    sumTri (n+1) (fun i j => if i+j ≤ n then f i j else 0) = sumTri n f := by
  rw [sumTri,sum_range_succ]
  simp only [Nat.add_sub_cancel_left, sum_range_one,add_zero,
    Nat.not_succ_le_self,ite_false]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [show n+1+1-i = n+1-i+1 by omega,sum_range_succ,ite_eq_right (by omega : ¬ i+(n+1-i) ≤ n), add_zero]
  refine sum_congr rfl fun j hj => ?_
  exact ite_eq_left (by have := mem_range.mp hj; omega)

theorem eval_add (n : ℕ) (p q : Form) (l : Corner → ℝ) :
    eval n (add p q) l = eval n p l + eval n q l := by
  simp only [eval,add,Int.cast_add,add_mul,sumTri_add]

theorem eval_step (n : ℕ) (p : Lin) (q : Form) (l : Corner → ℝ) :
    eval (n+1) (step n p q) l = p.atPoint l * eval n q l := by
  let F := fun i j => (q i j : ℝ) * atom n l i j
  have he (i j : ℕ) :
      (step n p q i j : ℝ) * atom (n+1) l i j =
      (if i = 0 then 0 else p.x * l 0 * F (i-1) j) +
      (if j = 0 then 0 else p.y * l 1 * F i (j-1)) +
      (if i+j ≤ n then p.z * l 2 * F i j else 0) := by
    have hx (hi : i ≠ 0) : atom (n+1) l i j = l 0 * atom n l (i-1) j := by
      unfold atom
      rw [show n+1-(i+j) = n-(i-1+j) by omega]
      have hh : l 0 ^ i = l 0 ^ (i-1) * l 0 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      rw [hh]
      ring
    have hy (hj : j ≠ 0) : atom (n+1) l i j = l 1 * atom n l i (j-1) := by
      unfold atom
      rw [show n+1-(i+j) = n-(i+(j-1)) by omega]
      have hh : l 1 ^ j = l 1 ^ (j-1) * l 1 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      rw [hh]
      ring
    have hz (h : i+j ≤ n) : atom (n+1) l i j = l 2 * atom n l i j := by
      unfold atom
      rw [show n+1-(i+j) = n-(i+j)+1 by omega,pow_succ]
      ring
    simp only [step,Int.cast_add,add_mul]
    congr 1
    · congr 1
      · split
        · simp
        · rename_i h; rw [hx h, Int.cast_mul]; unfold F; ring
      · split
        · simp
        · rename_i h; rw [hy h, Int.cast_mul]; unfold F; ring
    · split
      · rename_i h; rw [hz h, Int.cast_mul]; unfold F; ring
      · simp
  rw [eval]
  simp_rw [he]
  rw [sumTri_add,sumTri_add,shift_x n (fun i j => p.x * l 0 * F i j),
    shift_y n (fun i j => p.y * l 1 * F i j),shift_z n (fun i j => p.z * l 2 * F i j),sumTri_mul,sumTri_mul,sumTri_mul,
    Lin.atPoint,add_mul,add_mul]
  rfl

theorem eval_power (p : Lin) (n : ℕ) (c : ℤ) (l : Corner → ℝ) :
    eval n (power p n c) l = c * (p.atPoint l)^n := by
  induction n with
  | zero => simp [eval,power,sumTri,atom,full]
  | succ n ih => rw [power,eval_step,ih,pow_succ]; ring

theorem unity_val {l : Corner → ℝ} (hl : Barycentric l) : unity.atPoint l = 1 := by
  simpa [unity,Lin.atPoint,Fin.sum_univ_succ,add_assoc] using hl.total

theorem eval_right (A B : Lin) {l : Corner → ℝ} (hl : Barycentric l) :
    eval 8 (right A B) l = quartic (A.atPoint l) (B.atPoint l) := by
  simp only [right,eval_step,eval_add,eval_power,unity_val hl,one_mul,quartic]
  push_cast
  ring

theorem eval_left (c : Cell) (A : Lin) (q : Form) (l : Corner → ℝ) :
    eval 8 (left c A q) l =
    eval 3 q l * (c.X.atPoint l * c.Y.atPoint l * c.Z.atPoint l) * A.atPoint l^2 := by
  simp only [left,eval_step]
  ring

theorem eval_mono {n : ℕ} {f g : Form}
    (h : ∀ i j : Fin (n+1), i.val+j.val ≤ n → f i.val j.val ≤ g i.val j.val)
    {l : Corner → ℝ} (hl : Barycentric l) : eval n f l ≤ eval n g l := by
  unfold eval sumTri
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  have hh := mem_range.mp hi
  have hn := mem_range.mp hj
  have hu : f i j ≤ g i j := h ⟨i,hh⟩ ⟨j,by omega⟩ (by dsimp; omega)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu)
    (mul_nonneg (mul_nonneg (pow_nonneg (hl.nonneg 0) _) (pow_nonneg (hl.nonneg 1) _))
      (pow_nonneg (hl.nonneg 2) _))

theorem Lin.nonneg {p : Lin} (hp : p.nn) {l : Corner → ℝ} (hl : Barycentric l) :
    0 ≤ p.atPoint l := add_nonneg (add_nonneg (mul_nonneg (by exact_mod_cast hp.1) (hl.nonneg 0))
    (mul_nonneg (by exact_mod_cast hp.2.1) (hl.nonneg 1)))
    (mul_nonneg (by exact_mod_cast hp.2.2) (hl.nonneg 2))

theorem test_bound {c : Cell} {q : Cubic} (ht : test c q)
    {l : Corner → ℝ} (hl : Barycentric l) (hx : 0 < c.X.atPoint l)
    (hy : 0 < c.Y.atPoint l) (hz : 0 < c.Z.atPoint l) :
    0 ≤ eval 3 q.form l ∧
    1000000000 * charge Wave.limitRatio ((c.signal 1).atPoint l) ((c.signal 4).atPoint l) ≤
      eval 3 q.form l * (c.X.atPoint l * c.Y.atPoint l * c.Z.atPoint l) := by
  obtain ⟨ha,hb,hq,he⟩ := ht
  have hn : 0 ≤ eval 3 q.form l := by
    have hu := eval_mono (n := 3) (f := fun _ _ => 0) (g := q.form)
      (fun i j _ => hq i j) hl
    simpa [eval,sumTri] using hu
  refine ⟨hn,?_⟩
  have hr := mul_nonneg hn (mul_pos (mul_pos hx hy) hz).le
  rcases (Lin.nonneg ha hl).eq_or_lt with h|h
  · simpa [charge,← h] using hr
  rcases he with h₀|he
  · have hB : (c.signal 4).atPoint l = 0 := by
      simp [Lin.atPoint,h₀.1,h₀.2.1,h₀.2.2]
    simpa [hB,charge,penalty,response] using hr
  have hu := eval_mono (n := 8) (f := right (c.signal 1) (c.signal 4))
    (g := left c (c.signal 1) q.form) he hl
  rw [eval_right _ _ hl,eval_left] at hu
  exact (mul_le_mul_iff_left₀ (pow_pos h 2)).mp ((charge_bound h (Lin.nonneg hb hl)).trans hu)

end SpectralChen.Endpoint.Upper
end
end

-- CubatureRule.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Cubature.Rule
open Shape

structure Node where
  d : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  weight : ℤ

def nodes : List Node :=
  [⟨3,1,1,1,-84⟩,
   ⟨5,1,1,3,36⟩,
   ⟨5,1,3,1,36⟩,
   ⟨5,3,1,1,36⟩,
   ⟨7,1,1,5,-9⟩,
   ⟨7,1,3,3,-9⟩,
   ⟨7,1,5,1,-9⟩,
   ⟨7,3,1,3,-9⟩,
   ⟨7,3,3,1,-9⟩,
   ⟨7,5,1,1,-9⟩,
   ⟨9,1,1,7,1⟩,
   ⟨9,1,3,5,1⟩,
   ⟨9,1,5,3,1⟩,
   ⟨9,1,7,1,1⟩,
   ⟨9,3,1,5,1⟩,
   ⟨9,3,3,3,1⟩,
   ⟨9,3,5,1,1⟩,
   ⟨9,5,1,3,1⟩,
   ⟨9,5,3,1,1⟩,
   ⟨9,7,1,1,1⟩]

def weights (m : Node) : ℤ := m.weight * m.d^7

def base : ℕ := 11612160

def eval (m : Node) : Corner → ℝ := ![(m.x:ℝ)/m.d,(m.y:ℝ)/m.d,(m.z:ℝ)/m.d]

def valid (m : Node) := 0 < m.d ∧ m.x + m.y + m.z = m.d

instance (m : Node) : Decidable (valid m) := by unfold valid; infer_instance

def check (a b c : ℕ) : ℤ :=
  (nodes.map fun m => m.weight * (m.d:ℤ)^(7-(a+b+c)) * (m.x:ℤ)^a *
    (m.y:ℤ)^b * (m.z:ℤ)^c).sum

def expected (a b c : ℕ) : ℤ :=
  (base:ℤ) * 2 * a.factorial * b.factorial * c.factorial

def checks (a b c : ℕ) : Prop :=
  a+b+c ≤ 7 → check a b c * (2+(a+b+c)).factorial = expected a b c

instance (a b c : ℕ) : Decidable (checks a b c) := by unfold checks; infer_instance

theorem checked : ∀ a b c : Fin 8, checks a.val b.val c.val := by decide +kernel

theorem valid_nodes : ∀ m ∈ nodes, valid m := by decide +kernel

theorem eval_barycentric (m : Node) (h : valid m) : Barycentric (eval m) := by
  have hd : 0 < (m.d : ℝ) := by exact_mod_cast h.1
  constructor
  · intro i
    fin_cases i <;> simp [eval] <;> positivity
  · have he : (m.x:ℝ) + m.y + m.z = m.d := by exact_mod_cast h.2
    simp [eval,Fin.sum_univ_succ,← add_div,← add_assoc, he,hd.ne']

def quadrature (F : (Corner → ℝ) → ℝ) :=
  (nodes.map fun m => (weights m : ℝ) * F (eval m)).sum / base

def term (a b c : ℕ) (l : Corner → ℝ) := (l 0)^a * (l 1)^b * (l 2)^c

theorem term_node {a b c : ℕ} (h : a+b+c ≤ 7) (m : Node) (hm : valid m) :
    (weights m : ℝ) * term a b c (eval m) =
    ((m.weight * (m.d:ℤ)^(7-(a+b+c)) * (m.x:ℤ)^a * (m.y:ℤ)^b * (m.z:ℤ)^c : ℤ) : ℝ) := by
  have hd : 0 < (m.d : ℝ) := by exact_mod_cast hm.1
  simp [weights,term,eval,div_pow]
  have he : (m.d:ℝ)^7 = (m.d:ℝ)^(7-(a+b+c)) * ((m.d:ℝ)^a * m.d^b * m.d^c) := by
    rw [← pow_add,← pow_add,← pow_add,Nat.sub_add_cancel h]
  rw [he]
  field_simp

def exactMean (F : (Corner → ℝ) → ℝ) :=
  Integrable (fun r => F (coord 2 r)) (uniform 2) ∧
  (∫ r, F (coord 2 r) ∂uniform 2) = quadrature F

theorem term_exact {a b c : ℕ} (h : a+b+c ≤ 7) : exactMean (term a b c) := by
  let p : Corner → ℕ := ![a,b,c]
  have he : (fun r => term a b c (coord 2 r)) = monomial (n := 2) p := by
    ext r
    simp [term,p,coord,monomial,Fin.prod_univ_succ,mul_assoc]
  have ht : quadrature (term a b c) = (check a b c : ℝ) / base := by
    rw [quadrature,check,Int.cast_list_sum,List.map_map]
    exact congrArg (fun l : List ℝ => l.sum / base) (List.map_congr_left
      (fun m hm => term_node h m (valid_nodes m hm)))
  have hb : check a b c * (2+(a+b+c)).factorial = expected a b c :=
    checked ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ h
  have hc := congrArg (fun z : ℤ => (z:ℝ)) hb
  unfold expected at hc
  push_cast at hc
  simp only [← add_assoc] at hc
  have hd : (0:ℝ) < base := by norm_num [base]
  rw [exactMean,he,uniform_monomial,ht]
  refine ⟨uniform_monomial_integrable _,?_⟩
  simp only [p,Fin.prod_univ_succ,Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.prod_empty, Finset.sum_empty,mul_one,add_zero,
    ← add_assoc]
  rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial]]
  field_simp
  linarith only [hc]

inductive Poly (n : ℕ) : ((Corner → ℝ) → ℝ) → Prop where
  | mono (a b c : ℕ) (h : a+b+c ≤ n) : Poly n (term a b c)
  | add {F G} (hf : Poly n F) (hg : Poly n G) : Poly n (fun l => F l + G l)
  | scale {F} (k : ℝ) (hf : Poly n F) : Poly n (fun l => k * F l)
  | congr {F G} (hf : Poly n F) (h : ∀ l, Barycentric l → F l = G l) : Poly n G

variable {n k : ℕ} {F G : (Corner → ℝ) → ℝ}

theorem Poly.exact (hf : Poly n F) (h : n ≤ 7) : exactMean F := by
  induction hf with
  | mono a b c he => exact term_exact (he.trans h)
  | @add f g _ _ ih ig =>
    refine ⟨ih.1.add ig.1,?_⟩
    rw [integral_add ih.1 ig.1,ih.2,ig.2]
    simp only [quadrature,mul_add,List.sum_map_add,add_div]
  | @scale f k _ ih =>
    refine ⟨ih.1.const_mul _,?_⟩
    rw [integral_const_mul,ih.2]
    simp only [quadrature,mul_left_comm _ k,List.sum_map_mul_left,mul_div_assoc]
  | @congr f g _ he ih =>
    have hr : (fun r => f (coord 2 r)) =ᵐ[uniform 2] (fun r => g (coord 2 r)) :=
      (coord_barycentric 2).mono fun _ hh => he _ hh
    refine ⟨ih.1.congr hr,?_⟩
    rw [← integral_congr_ae hr,ih.2,quadrature,quadrature]
    exact congrArg (fun l : List ℝ => l.sum / base) (List.map_congr_left (fun m hm =>
      congrArg ((weights m : ℝ) * ·) (he _ (eval_barycentric m (valid_nodes m hm)))))

theorem Poly.weaken (hf : Poly n F) (h : n ≤ k) : Poly k F := by
  induction hf with
  | mono a b c he => exact .mono _ _ _ (he.trans h)
  | add _ _ ih ig => exact ih.add ig
  | scale c _ ih => exact ih.scale c
  | congr _ he ih => exact ih.congr he

theorem Poly.term_mul {a b c : ℕ} (hh : a+b+c ≤ n) (hg : Poly k G) :
    Poly (n+k) (fun l => term a b c l * G l) := by
  induction hg with
  | mono x y z he =>
    refine (Poly.mono (a+x) (b+y) (c+z) (by omega : a+x+(b+y)+(c+z) ≤ n+k)).congr ?_
    intro l _
    simp only [term,pow_add]
    ring
  | add _ _ ih ig => exact (ih.add ig).congr fun _ _ => (mul_add _ _ _).symm
  | scale d _ ih => exact (ih.scale d).congr fun _ _ => mul_left_comm _ _ _
  | congr _ he ih => exact ih.congr fun l hl => congrArg (_ * ·) (he l hl)

theorem Poly.mul (hf : Poly n F) (hg : Poly k G) : Poly (n+k) (fun l => F l * G l) := by
  induction hf with
  | mono a b c he => exact hg.term_mul he
  | add _ _ ih ig => exact (ih.add ig).congr fun _ _ => (add_mul _ _ _).symm
  | scale d _ ih => exact (ih.scale d).congr fun _ _ => (mul_assoc _ _ _).symm
  | congr _ he ih => exact ih.congr fun l hl => congrArg (· * _) (he l hl)

theorem Poly.sub (hf : Poly n F) (hg : Poly n G) : Poly n (fun l => F l - G l) :=
  (hf.add (hg.scale (-1))).congr (fun _ _ => by ring)

theorem Poly.sq (hf : Poly n F) : Poly (n+n) (fun l => (F l)^2) :=
  (hf.mul hf).congr (fun _ _ => (pow_two _).symm)

theorem Poly.coord (i : Corner) : Poly 1 (fun l => l i) := by
  fin_cases i
  · exact (Poly.mono 1 0 0 (by decide : 1+0+0 ≤ 1)).congr fun _ _ => by simp [term]
  · exact (Poly.mono 0 1 0 (by decide : 0+1+0 ≤ 1)).congr fun _ _ => by simp [term]
  · exact (Poly.mono 0 0 1 (by decide : 0+0+1 ≤ 1)).congr fun _ _ => by simp [term]

theorem Poly.const (x : ℝ) : Poly n (fun _ => x) :=
  ((Poly.mono 0 0 0 (Nat.zero_le n)).scale x).congr (fun _ _ => by simp [term])

end SpectralChen.Cubature.Rule
end
end

-- CubatureScore.lean
section
namespace SpectralChen.Endpoint.Dual
open Cubature Cubature.Rule

structure Q where
  zz : ℤ
  yz : ℤ
  yy : ℤ
  xz : ℤ
  xy : ℤ
  xx : ℤ

def scale : ℕ := 1000000

def Q.eval (q : Q) (x y z : ℤ) :=
  q.zz*z*z + q.yz*y*z + q.yy*y*y + q.xz*x*z + q.xy*x*y + q.xx*x*x

structure Cell where
  x : ℤ
  y : ℤ
  z : ℤ
  s : ℤ

def up (i j : ℕ) : Cell := ⟨i,j,19-(i:ℤ)-j,1⟩
def down (i j : ℕ) : Cell := ⟨(i:ℤ)+1,(j:ℤ)+1,19-(i:ℤ)-j,-1⟩

def part (d t : ℤ) :=
  let e := max (7*d-t) 0
  let c := max (3*d-t) 0
  43*d*e + 7*(e*e) - 20*d*c

def delta (d t : ℤ) := part d t - part d (20*d-t)

def value (d x y z : ℤ) :=
  584*(d*d) - delta d x - delta d y - delta d z

def nodeScore (c : Cell) (q : Q) (m : Node) : ℤ :=
  let d := (m.d : ℤ)
  let x := c.x*d + c.s*m.x
  let y := c.y*d + c.s*m.y
  let z := c.z*d + c.s*m.z
  let p := q.eval m.x m.y m.z
  let f := value d x y z
  m.weight * (8*scale*f*p*(d*d*d) - x*y*z*(p*p))

def score (c : Cell) (q : Q) : ℤ := (nodes.map (nodeScore c q)).sum

def row (n : ℕ) (f : ℕ → ℤ) := (List.range n |>.map f).sum

def total (g h : ℕ → ℕ → Q) :=
  row 20 (fun i => row (20-i) (fun j => score (up i j) (g i j)) +
    row (19-i) (fun j => score (down i j) (h i j)))

end SpectralChen.Endpoint.Dual
end

-- CubatureModel.lean
section
noncomputable section
namespace SpectralChen.Endpoint.Dual
open Cubature Cubature.Rule Wave

def Cell.valid (c : Cell) :=
  (c.s = 1 ∧ 0 ≤ c.x ∧ 0 ≤ c.y ∧ 0 ≤ c.z ∨
    c.s = -1 ∧ 1 ≤ c.x ∧ 1 ≤ c.y ∧ 1 ≤ c.z) ∧ c.x+c.y+c.z+c.s = 20

theorem up_valid {i j : ℕ} (hi : i < 20) (hj : j < 20-i) : (up i j).valid := by
  simp only [Cell.valid,up]
  exact ⟨Or.inl ⟨trivial,by omega,by omega,by omega⟩,by ring⟩

theorem down_valid {i j : ℕ} (hi : i < 20) (hj : j < 19-i) : (down i j).valid := by
  simp only [Cell.valid,down]
  exact ⟨Or.inr ⟨trivial,by omega,by omega,by omega⟩,by ring⟩

def quad (q : Q) (l : Corner → ℝ) :=
  q.zz*l 2*l 2 + q.yz*l 1*l 2 + q.yy*l 1*l 1 +
  q.xz*l 0*l 2 + q.xy*l 0*l 1 + q.xx*l 0*l 0

def G (u : ℝ) := 43*ramp (7-u) + 7*ramp (7-u)^2 - 20*ramp (3-u)
def D (u : ℝ) := G u - G (20-u)
def F (x y z : ℝ) := 584 - D x - D y - D z

def X (c : Cell) (l : Corner → ℝ) := c.x + c.s*l 0
def Y (c : Cell) (l : Corner → ℝ) := c.y + c.s*l 1
def Z (c : Cell) (l : Corner → ℝ) := c.z + c.s*l 2

def model (c : Cell) (q : Q) (l : Corner → ℝ) :=
  8*(scale:ℝ) * F (X c l) (Y c l) (Z c l) * quad q l -
    X c l * Y c l * Z c l * (quad q l * quad q l)

theorem bary_sum {l : Corner → ℝ} (hl : Barycentric l) : l 0 + l 1 + l 2 = 1 := by
  simpa [Fin.sum_univ_succ, add_assoc] using hl.total

theorem bary_le {l : Corner → ℝ} (hl : Barycentric l) (i : Corner) : l i ≤ 1 := by
  rw [← hl.total]
  exact Finset.single_le_sum (fun j _ => hl.nonneg j) (Finset.mem_univ _)

theorem coord_poly (a b : ℤ) (i : Corner) :
    Poly 1 (fun l => (a:ℝ) + b*l i) :=
  (Poly.const _).add ((Poly.coord i).scale _)

theorem ramp_poly (a b : ℤ) (hb : b = 1 ∨ b = -1) (i : Corner) :
    Poly 1 (fun l => ramp ((a:ℝ) + b*l i)) := by
  rcases hb with rfl|rfl
  · by_cases h : 0 ≤ a
    · refine (coord_poly a 1 i).congr fun l hl => (ramp_pos ?_).symm
      exact add_nonneg (by exact_mod_cast h) (mul_nonneg (by norm_num) (hl.nonneg i))
    · refine (Poly.const 0).congr fun l hl => (ramp_neg ?_).symm
      have ha : (a:ℝ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
      push_cast
      linarith [bary_le hl i]
  · by_cases h : 1 ≤ a
    · refine (coord_poly a (-1) i).congr fun l hl => (ramp_pos ?_).symm
      have ha : (1:ℝ) ≤ a := by exact_mod_cast h
      push_cast
      linarith [bary_le hl i]
    · refine (Poly.const 0).congr fun l hl => (ramp_neg ?_).symm
      have ha : (a:ℝ) ≤ 0 := by exact_mod_cast (by omega : a ≤ 0)
      push_cast
      linarith [hl.nonneg i]

theorem G_poly (a b : ℤ) (hb : b = 1 ∨ b = -1) (i : Corner) :
    Poly 2 (fun l => G ((a:ℝ) + b*l i)) := by
  have hr (n : ℤ) : Poly 1 (fun l => ramp ((n:ℝ) - (a + b*l i))) := by
    refine (ramp_poly (n-a) (-b) (by omega) i).congr ?_
    intro l _
    push_cast
    ring_nf
  have h₁ : Poly 1 (fun l => ramp (7 - (a + b*l i))) := by simpa using hr 7
  have h₂ : Poly 1 (fun l => ramp (3 - (a + b*l i))) := by simpa using hr 3
  exact (((h₁.weaken (by decide : 1 ≤ 2)).scale _).add (h₁.sq.scale _)).sub
    ((h₂.weaken (by decide : 1 ≤ 2)).scale _)

theorem D_poly (a b : ℤ) (hb : b = 1 ∨ b = -1) (i : Corner) :
    Poly 2 (fun l => D ((a:ℝ) + b*l i)) := by
  refine ((G_poly a b hb i).sub (G_poly (20-a) (-b) (by omega) i)).congr ?_
  intro l _
  unfold D
  push_cast
  ring_nf

theorem quad_poly (q : Q) : Poly 2 (quad q) := by
  have h (a : ℤ) (i j : Corner) : Poly 2 (fun l => a * l i * l j) :=
    ((Poly.coord i).scale _).mul (Poly.coord j)
  exact (((((h q.zz 2 2).add (h q.yz 1 2)).add (h q.yy 1 1)).add
    (h q.xz 0 2)).add (h q.xy 0 1)).add (h q.xx 0 0)

theorem model_poly {c : Cell} (hc : c.valid) (q : Q) : Poly 7 (model c q) := by
  have hs : c.s = 1 ∨ c.s = -1 := hc.1.imp And.left And.left
  have hf : Poly 2 (fun l => F (X c l) (Y c l) (Z c l)) :=
    (((Poly.const 584).sub (D_poly c.x c.s hs 0)).sub (D_poly c.y c.s hs 1)).sub
      (D_poly c.z c.s hs 2)
  have hp : Poly 3 (fun l => X c l * Y c l * Z c l) :=
    ((coord_poly c.x c.s 0).mul (coord_poly c.y c.s 1)).mul (coord_poly c.z c.s 2)
  exact (((hf.scale _).mul (quad_poly q)).weaken (by decide : 2+2 ≤ 7)).sub
    (hp.mul ((quad_poly q).mul (quad_poly q)))

end SpectralChen.Endpoint.Dual
end
end

-- CubatureScale.lean
section
noncomputable section
open MeasureTheory
namespace SpectralChen.Endpoint.Dual
open Cubature Cubature.Rule Wave

theorem ramp_scale {d : ℝ} (hd : 0 ≤ d) (x : ℝ) : ramp (d*x) = d*ramp x := by
  rw [ramp,ramp,mul_max_of_nonneg _ _ hd,mul_zero]

theorem part_eq {d t : ℤ} (hd : 0 < (d:ℝ)) {x : ℝ} (he : (t:ℝ) = d*x) :
    (part d t : ℝ) = (d:ℝ)^2 * G x := by
  have hx (a : ℝ) : max (a*d - t) 0 = d*ramp (a-x) := by
    rw [← ramp_scale hd.le, ramp,he]
    ring_nf
  simp only [part,G]
  push_cast
  rw [hx,hx]
  ring

theorem delta_eq {d t : ℤ} (hd : 0 < (d:ℝ)) {x : ℝ} (he : (t:ℝ) = d*x) :
    (delta d t : ℝ) = (d:ℝ)^2 * D x := by
  rw [delta,Int.cast_sub,part_eq hd he,part_eq hd (x := 20-x), D,mul_sub]
  push_cast
  rw [he]
  ring

theorem value_eq {d x y z : ℤ} (hd : 0 < (d:ℝ)) {a b c : ℝ}
    (ha : (x:ℝ) = d*a) (hb : (y:ℝ) = d*b) (hc : (z:ℝ) = d*c) :
    (value d x y z : ℝ) = (d:ℝ)^2 * F a b c := by
  simp only [value, Int.cast_sub,delta_eq hd ha,delta_eq hd hb,delta_eq hd hc, F]
  push_cast
  ring

theorem quad_eval (q : Q) (m : Node) (hm : Rule.valid m) :
    (q.eval m.x m.y m.z : ℝ) = (m.d : ℝ)^2 * quad q (Rule.eval m) := by
  have hd : (0:ℝ) < m.d := by exact_mod_cast hm.1
  simp [Q.eval,quad,Rule.eval]
  field_simp

theorem score_node (c : Cell) (q : Q) (m : Node) (hm : Rule.valid m) :
    (weights m : ℝ) * model c q (Rule.eval m) = (nodeScore c q m : ℝ) := by
  let d := (m.d:ℤ)
  let x := c.x*d + c.s*m.x
  let y := c.y*d + c.s*m.y
  let z := c.z*d + c.s*m.z
  let p := q.eval m.x m.y m.z
  have hd : (0:ℝ) < d := by unfold d; exact_mod_cast hm.1
  have hx : (x:ℝ) = (d:ℝ) * X c (Rule.eval m) := by
    unfold x X
    simp [Rule.eval,d]
    have hd' : 0 < (m.d:ℝ) := by exact_mod_cast hm.1
    field_simp
  have hy : (y:ℝ) = (d:ℝ) * Y c (Rule.eval m) := by
    unfold y Y
    simp [Rule.eval,d]
    have hd' : 0 < (m.d:ℝ) := by exact_mod_cast hm.1
    field_simp
  have hz : (z:ℝ) = (d:ℝ) * Z c (Rule.eval m) := by
    unfold z Z
    simp [Rule.eval,d]
    have hd' : 0 < (m.d:ℝ) := by exact_mod_cast hm.1
    field_simp
  change (weights m : ℝ) * model c q (Rule.eval m) =
    ((m.weight * (8*scale*value d x y z*p*(d*d*d) - x*y*z*(p*p)) : ℤ) : ℝ)
  simp only [Rule.weights,model,Int.cast_mul,Int.cast_sub,value_eq hd hx hy hz,
    hx,hy,hz,p,quad_eval q m hm,d]
  push_cast
  ring

theorem score_eq {c : Cell} (hc : c.valid) (q : Q) :
    (∫ r, model c q (coord 2 r) ∂uniform 2) = (score c q : ℝ) / base := by
  rw [((model_poly hc q).exact le_rfl).2,score,Int.cast_list_sum,List.map_map,quadrature]
  exact congrArg (fun l : List ℝ => l.sum / base) (List.map_congr_left
    (fun m hm => score_node c q m (valid_nodes m hm)))

end SpectralChen.Endpoint.Dual
end
end

-- CubatureDual.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Endpoint.Dual
open Cubature Cubature.Rule Shape

theorem ramp_reduce (x : ℝ) :
    G (20*x) = 2000 * ((43/100)*Wave.ramp (7/20-x) +
      7/5 * Wave.ramp (7/20-x)^2 - (1/5)*Wave.ramp (3/20-x)) := by
  rw [G, show 7-20*x = 20*(7/20-x) by ring, show 3-20*x = 20*(3/20-x) by ring,
    ramp_scale (by norm_num : (0:ℝ) ≤ 20), ramp_scale (by norm_num : (0:ℝ) ≤ 20)]
  ring

theorem diff_three (φ : ℝ → ℝ) {x y z : ℝ} (h : x+y+z = 1) (t : ℝ) :
    Wave.diff φ [x,y,z] t =
      φ t - φ (t-x) - φ (t-y) - φ (t-z)
        + φ (t-(1-x)) + φ (t-(1-y)) + φ (t-(1-z)) - φ (t-1) := by
  simp only [Wave.diff]
  rw [show t-x-y-z = t-1 by linarith,show t-x-y = t-(1-z) by linarith,
    show t-x-z = t-(1-y) by linarith,show t-y-z = t-(1-x) by linarith]
  ring

theorem numerator_three {x y z : ℝ} (h : x+y+z = 1) :
    F (20*x) (20*y) (20*z) = 2000 * numeratorAt e₀ [x,y,z] := by
  have he (t : ℝ) : 20-20*t = 20*(1-t) := by ring
  simp only [F,D,he,ramp_reduce,numeratorAt,Wave.X,Wave.Y,diff_three _ h,
    Wave.ramp_pos e₀_pos.le, Wave.ramp_pos Wave.c_pos.le,
    Wave.ramp_neg (show e₀-1 ≤ 0 by norm_num [e₀]),
    Wave.ramp_neg (show Wave.c-1 ≤ 0 by norm_num [Wave.c])]
  unfold Wave.alpha Wave.beta Wave.j Wave.c e₀
  ring

def denom : ℝ := 8000 * (scale:ℝ)^2 * Wave.c

theorem denom_pos : 0 < denom := by norm_num [denom,scale,Wave.c]

def parts (c : Cell) (l : Corner → ℝ) := [X c l/20, Y c l/20, Z c l/20]

theorem coord_sum (c : Cell) (hc : c.valid) {l : Corner → ℝ} (hl : Barycentric l) :
    X c l + Y c l + Z c l = 20 := by
  have he : (c.x:ℝ) + c.y + c.z + c.s = 20 := by exact_mod_cast hc.2
  unfold X Y Z
  linarith only [he,congrArg (fun t => (c.s:ℝ)*t) (bary_sum hl)]

theorem coord_pos {c : Cell} (hc : c.valid) {l : Corner → ℝ} (hl : Barycentric l)
    (hp : ∀ i, 0 < l i) : 0 < X c l ∧ 0 < Y c l ∧ 0 < Z c l := by
  unfold X Y Z
  rcases hc.1 with ⟨hs,hx,hy,hz⟩|⟨hs,hx,hy,hz⟩
  · rw [hs]
    push_cast
    exact ⟨add_pos_of_nonneg_of_pos (by exact_mod_cast hx) (by simpa using hp 0), add_pos_of_nonneg_of_pos (by exact_mod_cast hy) (by simpa using hp 1), add_pos_of_nonneg_of_pos (by exact_mod_cast hz) (by simpa using hp 2)⟩
  · have h₁ : 1 ≤ (c.x:ℝ) := by exact_mod_cast hx
    have h₂ : 1 ≤ (c.y:ℝ) := by exact_mod_cast hy
    have h₃ : 1 ≤ (c.z:ℝ) := by exact_mod_cast hz
    rw [hs]
    push_cast
    exact ⟨by linarith [bary_sum hl,hp 1,hp 2], by linarith [bary_sum hl,hp 0,hp 2],
      by linarith [bary_sum hl,hp 0,hp 1]⟩

theorem minorant_scalar (f p : ℝ) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (8*(scale:ℝ)*f*p - x*y*z*(p*p)) / denom ≤
      ((f/2000)^2/Wave.c) / (x/20*(y/20*(z/20))) := by
  have hc := Wave.c_pos
  have hs : (0:ℝ) < scale := by norm_num [scale]
  unfold denom
  field_simp
  nlinarith only [sq_nonneg (4*(scale:ℝ)*f-x*y*z*p)]

theorem model_le {c : Cell} (hc : c.valid) (q : Q) {l : Corner → ℝ}
    (hl : Barycentric l) (hp : ∀ i, 0 < l i) :
    ENNReal.ofReal (model c q l / denom) ≤ columnDensity (parts c l) := by
  obtain ⟨hx,hy,hz⟩ := coord_pos hc hl hp
  have hn : ∀ t ∈ parts c l, 0 < t := by
    simp [parts,hx,hy,hz]
  have he : numeratorAt e₀ (parts c l) = F (X c l) (Y c l) (Z c l) / 2000 := by
    have hs : X c l / 20 + Y c l / 20 + Z c l / 20 = 1 := by linarith [coord_sum c hc hl]
    have hv := numerator_three hs
    rw [show 20*(X c l/20) = X c l by ring,show 20*(Y c l/20) = Y c l by ring,
      show 20*(Z c l/20) = Z c l by ring] at hv
    unfold parts
    linarith only [hv]
  rw [column_eq hn,V₀,columnAt,div_pow,Real.sq_sqrt Wave.c_pos.le,he]
  simp only [parts,List.prod_cons,List.prod_nil,mul_one]
  exact ENNReal.ofReal_le_ofReal (minorant_scalar _ _ hx hy hz)

theorem score_le {c : Cell} (hc : c.valid) (q : Q) :
    ENNReal.ofReal ((score c q : ℝ) / base / denom) ≤
      ∫⁻ r, columnDensity (parts c (coord 2 r)) ∂uniform 2 := by
  rw [← score_eq hc,← integral_div]
  refine (minorant (((model_poly hc q).exact le_rfl).1.div_const denom)).trans
    (lintegral_mono_ae ?_)
  filter_upwards [coord_barycentric 2,uniform_inside 2] with r hr hr'
  exact model_le hc q hr hr'.1

end SpectralChen.Endpoint.Dual
end
end

-- CubatureLinear.lean
section
noncomputable section
namespace SpectralChen.Endpoint.Upper
open Cubature Shape

def Lin.aligned (p : Lin) :=
  ∃ n : ℤ, (n ≤ p.x ∧ p.x ≤ n+1) ∧ (n ≤ p.y ∧ p.y ≤ n+1) ∧ (n ≤ p.z ∧ p.z ≤ n+1)

def Lin.clip (p : Lin) (t : ℤ) : Lin := ⟨max (t-p.x) 0,max (t-p.y) 0,max (t-p.z) 0⟩

def Lin.complement (p : Lin) : Lin := ⟨10-p.x,10-p.y,10-p.z⟩

def Lin.reading (p : Lin) (t : ℤ) : Lin := ⟨ramp t p.x,ramp t p.y,ramp t p.z⟩

theorem Lin.clip_eq {p : Lin} (hp : p.aligned) (t : ℤ) {l : Corner → ℝ}
    (hl : Barycentric l) :
    (p.clip t).atPoint l = Wave.ramp ((t:ℝ) - p.atPoint l) := by
  obtain ⟨n,hx,hy,hz⟩ := hp
  have he := Dual.bary_sum hl
  have ht (f : Lin) (h : f.nn) : 0 ≤ f.atPoint l := Lin.nonneg h hl
  rcases le_or_gt t n with h|h
  · have hf := ht ⟨p.x-t,p.y-t,p.z-t⟩ (by simp only [Lin.nn]; omega)
    simp only [Lin.atPoint,Int.cast_sub] at hf
    rw [Wave.ramp_neg]
    · simp [Lin.atPoint,clip,max_eq_right (by omega : t-p.x ≤ 0),
        max_eq_right (by omega : t-p.y ≤ 0),max_eq_right (by omega : t-p.z ≤ 0)]
    · unfold Lin.atPoint
      linarith only [hf,congrArg (fun x => (t:ℝ)*x) he]
  · have hf := ht ⟨t-p.x,t-p.y,t-p.z⟩ (by simp only [Lin.nn]; omega)
    simp only [Lin.atPoint,Int.cast_sub] at hf
    rw [Wave.ramp_pos]
    · simp only [Lin.atPoint,clip,max_eq_left (by omega : 0 ≤ t-p.x),
        max_eq_left (by omega : 0 ≤ t-p.y),max_eq_left (by omega : 0 ≤ t-p.z),Int.cast_sub]
      linarith only [congrArg (fun x => (t:ℝ)*x) he]
    · unfold Lin.atPoint
      linarith only [hf,congrArg (fun x => (t:ℝ)*x) he]

theorem Lin.reading_eq {p : Lin} (hp : p.aligned) (t : ℤ) {l : Corner → ℝ}
    (hl : Barycentric l) :
    (p.reading t).atPoint l = Wave.ramp ((t:ℝ) - p.atPoint l) -
      Wave.ramp ((t:ℝ) - (10-p.atPoint l)) := by
  have hc : p.complement.aligned := by
    obtain ⟨n,hx,hy,hz⟩ := hp
    exact ⟨9-n,by simp only [complement]; omega⟩
  have he : p.complement.atPoint l = 10 - p.atPoint l := by
    simp only [Lin.complement,Lin.atPoint,Int.cast_sub,Int.cast_ofNat]
    linarith only [Dual.bary_sum hl]
  rw [← Lin.clip_eq hp t hl,← he,← Lin.clip_eq hc t hl]
  simp only [Lin.atPoint,reading,ramp,clip,complement,Int.cast_sub]
  ring

def Cell.valid (c : Cell) :=
  (c.s = 1 ∧ 0 ≤ c.x ∧ 0 ≤ c.y ∧ 0 ≤ c.z ∨
    c.s = -1 ∧ 1 ≤ c.x ∧ 1 ≤ c.y ∧ 1 ≤ c.z) ∧ c.x+c.y+c.z+c.s = 10

theorem aligned {c : Cell} (hc : c.valid) :
    c.X.aligned ∧ c.Y.aligned ∧ c.Z.aligned := by
  simp only [Lin.aligned,Cell.X,Cell.Y,Cell.Z]
  rcases hc.1 with h|h
  · exact ⟨⟨c.x,by omega⟩,⟨c.y,by omega⟩,⟨c.z,by omega⟩⟩
  · exact ⟨⟨c.x-1,by omega⟩,⟨c.y-1,by omega⟩,⟨c.z-1,by omega⟩⟩

theorem linear_coords (c : Cell) {l : Corner → ℝ} (hl : Barycentric l) :
    c.X.atPoint l = c.x + c.s*l 0 ∧ c.Y.atPoint l = c.y + c.s*l 1 ∧
    c.Z.atPoint l = c.z + c.s*l 2 := by
  have he (z : ℤ) := congrArg (fun t => (z:ℝ)*t) (Dual.bary_sum hl)
  simp only [Cell.X,Cell.Y,Cell.Z,Lin.atPoint,Int.cast_add]
  exact ⟨by linarith only [he c.x],by linarith only [he c.y],by linarith only [he c.z]⟩

theorem cell_sum {c : Cell} (hc : c.valid) {l : Corner → ℝ} (hl : Barycentric l) :
    c.X.atPoint l + c.Y.atPoint l + c.Z.atPoint l = 10 := by
  obtain ⟨hx,hy,hz⟩ := linear_coords c hl
  have he : (c.x:ℝ)+c.y+c.z+c.s = 10 := by exact_mod_cast hc.2
  linarith only [hx,hy,hz,he,congrArg (fun t => (c.s:ℝ)*t) (Dual.bary_sum hl)]

def Cell.parts (c : Cell) (l : Corner → ℝ) :=
  [c.X.atPoint l/10,c.Y.atPoint l/10,c.Z.atPoint l/10]

theorem signal_eq {c : Cell} (hc : c.valid) {l : Corner → ℝ} (hl : Barycentric l)
    {t : ℤ} (ht : 0 ≤ t) (hu : t ≤ 10) :
    Wave.X (c.parts l) ((t:ℝ)/10) = (c.signal t).atPoint l / 10 := by
  have he : (c.signal t).atPoint l = (t:ℝ) - (c.X.reading t).atPoint l -
      (c.Y.reading t).atPoint l - (c.Z.reading t).atPoint l := by
    simp only [Cell.signal,Lin.atPoint,read,Cell.X,Cell.Y,Cell.Z,Lin.reading,Int.cast_sub]
    linarith only [congrArg (fun y => (t:ℝ)*y) (Dual.bary_sum hl)]
  obtain ⟨hx,hy,hz⟩ := aligned hc
  have hs : c.X.atPoint l/10 + c.Y.atPoint l/10 + c.Z.atPoint l/10 = 1 := by
    linarith only [cell_sum hc hl]
  have hr (u : ℝ) : Wave.ramp ((t:ℝ)/10-u/10) =
      Wave.ramp ((t:ℝ)-u)/10 := by
    rw [show (t:ℝ)/10-u/10 = (1/10)*((t:ℝ)-u) by ring,Dual.ramp_scale (by norm_num)]
    ring
  have hr' (u : ℝ) : Wave.ramp ((t:ℝ)/10-(1-u/10)) =
      Wave.ramp ((t:ℝ)-(10-u))/10 := by
    rw [show (1:ℝ)-u/10 = (10-u)/10 by ring,hr]
  have h₁ : 0 ≤ (t:ℝ) := by exact_mod_cast ht
  have h₂ : (t:ℝ) ≤ 10 := by exact_mod_cast hu
  rw [Wave.X,Cell.parts,Dual.diff_three _ hs,he,Lin.reading_eq hx _ hl,Lin.reading_eq hy _ hl,
    Lin.reading_eq hz _ hl,Wave.ramp_pos (by positivity : 0 ≤ (t:ℝ)/10),
    Wave.ramp_neg (by linarith : (t:ℝ)/10-1 ≤ 0)]
  simp only [hr',hr]
  ring

end SpectralChen.Endpoint.Upper
end
end

-- CubatureCubic.lean
section
noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal
namespace SpectralChen.Endpoint.Upper
open Cubature Shape

theorem atom_mean (i j : ℕ) (h : i+j ≤ 3) :
    Integrable (fun r => atom 3 (coord 2 r) i j) (uniform 2) ∧
    (∫ r, atom 3 (coord 2 r) i j ∂uniform 2) =
      (i.factorial : ℝ) * j.factorial * (3-(i+j)).factorial / 60 := by
  let p : Corner → ℕ := ![i,j,3-(i+j)]
  have he : (fun r => atom 3 (coord 2 r) i j) = monomial (n := 2) p := by
    ext r
    simp [atom,coord,monomial,p,Fin.prod_univ_succ,mul_assoc]
  have hs : (∑ k, p k) = 3 := by simp [p,Fin.sum_univ_succ,← add_assoc,Nat.add_sub_of_le h]
  rw [he,uniform_monomial,hs]
  refine ⟨uniform_monomial_integrable _,?_⟩
  norm_num [p,Fin.prod_univ_succ,Nat.factorial]
  ring

theorem form_mean (q : Form) :
    Integrable (fun r => eval 3 q (coord 2 r)) (uniform 2) ∧
    (∫ r, eval 3 q (coord 2 r) ∂uniform 2) =
      ∑ i ∈ range 4, ∑ j ∈ range (4-i), (q i j : ℝ) *
        ((i.factorial : ℝ) * j.factorial * (3-(i+j)).factorial / 60) := by
  unfold eval sumTri
  norm_num only [show (3:ℕ)+1 = 4 by rfl]
  let F := fun i j r => (q i j : ℝ) * atom 3 (coord 2 r) i j
  have hi (i j : ℕ) (h : i+j ≤ 3) : Integrable (F i j) (uniform 2) :=
    (atom_mean i j h).1.const_mul _
  have hg (i : ℕ) : Integrable (fun r => ∑ j ∈ range (4-i), F i j r) (uniform 2) :=
    integrable_finsetSum _ (fun j hj => hi i j (by have := mem_range.mp hj;omega))
  refine ⟨integrable_finsetSum (range 4) (fun i _ => hg i),?_⟩
  change (∫ r, ∑ i ∈ range 4, ∑ j ∈ range (4-i), F i j r ∂uniform 2) = _
  rw [integral_finsetSum _ (fun i _ => hg i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j hj => hi i j (by have := mem_range.mp hj;omega))]
  refine sum_congr rfl fun j hj => ?_
  unfold F
  rw [integral_const_mul,(atom_mean i j (by have := mem_range.mp hj;omega)).2]

theorem cubic_mean (q : Cubic) :
    Integrable (fun r => eval 3 q.form (coord 2 r)) (uniform 2) ∧
    (∫ r, eval 3 q.form (coord 2 r) ∂uniform 2) = (q.score : ℝ) / 60 := by
  refine ⟨(form_mean _).1,(form_mean _).2.trans ?_⟩
  norm_num [Finset.sum_range_succ,Cubic.form,Cubic.score,Nat.factorial]
  ring

theorem unit_positive {c : Cell} (hc : c.valid) {l : Corner → ℝ} (hl : Barycentric l)
    (hp : ∀ i, 0 < l i) : 0 < c.X.atPoint l ∧ 0 < c.Y.atPoint l ∧ 0 < c.Z.atPoint l := by
  obtain ⟨hx,hy,hz⟩ := linear_coords c hl
  rw [hx,hy,hz]
  rcases hc.1 with ⟨hs,hx,hy,hz⟩|⟨hs,hx,hy,hz⟩
  · rw [hs]
    push_cast
    exact ⟨add_pos_of_nonneg_of_pos (by exact_mod_cast hx) (by simpa using hp 0), add_pos_of_nonneg_of_pos (by exact_mod_cast hy) (by simpa using hp 1), add_pos_of_nonneg_of_pos (by exact_mod_cast hz) (by simpa using hp 2)⟩
  · have h₁ : 1 ≤ (c.x:ℝ) := by exact_mod_cast hx
    have h₂ : 1 ≤ (c.y:ℝ) := by exact_mod_cast hy
    have h₃ : 1 ≤ (c.z:ℝ) := by exact_mod_cast hz
    rw [hs]
    push_cast
    exact ⟨by linarith [Dual.bary_sum hl,hp 1,hp 2],by linarith [Dual.bary_sum hl,hp 0,hp 2],
      by linarith [Dual.bary_sum hl,hp 0,hp 1]⟩

theorem row_eval {c : Cell} (hc : c.valid) {l : Corner → ℝ} (hl : Barycentric l) :
    endpointDensity (c.parts l) =
    charge Wave.limitRatio ((c.signal 1).atPoint l) ((c.signal 4).atPoint l) / 10 := by
  have h₁ : Wave.X (c.parts l) Wave.a = (c.signal 1).atPoint l / 10 := by
    simpa only [Int.cast_one,Wave.a] using signal_eq hc hl (t := 1) (by decide) (by decide)
  have h₂ : Wave.X (c.parts l) b₀ = (c.signal 4).atPoint l / 10 := by
    have he := signal_eq hc hl (t := 4) (by decide) (by decide)
    rw [show (↑(4:ℤ):ℝ)/10 = b₀ by norm_num [b₀]] at he
    exact he
  rw [endpointDensity, Wave.A, B₀, h₁,h₂,charge_scale,Real.sq_sqrt Wave.a_pos.le,
    charge_scale,Wave.a]
  ring

theorem row_majorant {c : Cell} {q : Cubic} (hc : c.valid) (ht : test c q)
    {l : Corner → ℝ} (hl : Barycentric l) (hp : ∀ i, 0 < l i) :
    0 ≤ eval 3 q.form l / 10000000 ∧
    rowDensity (c.parts l) ≤ ENNReal.ofReal (eval 3 q.form l / 10000000) := by
  obtain ⟨hx,hy,hz⟩ := unit_positive hc hl hp
  obtain ⟨hn,he⟩ := test_bound ht hl hx hy hz
  have hL : ∀ t ∈ c.parts l, 0 < t := by simp [Cell.parts,hx,hy,hz]
  refine ⟨by positivity,?_⟩
  rw [rowDensity,weighted,weighted_eq hL,row_eval hc hl]
  apply ENNReal.ofReal_le_ofReal
  simp only [Cell.parts,List.prod_cons,List.prod_nil,mul_one]
  field_simp
  linarith only [he]

theorem local_upper {c : Cell} {q : Cubic} (hc : c.valid) (ht : test c q) :
    0 ≤ (q.score : ℝ)/60/10000000 ∧
    (∫⁻ r, rowDensity (c.parts (coord 2 r)) ∂uniform 2) ≤
      ENNReal.ofReal ((q.score : ℝ)/60/10000000) := by
  have he : ∀ᵐ r ∂uniform 2, 0 ≤ eval 3 q.form (coord 2 r) / 10000000 ∧
      rowDensity (c.parts (coord 2 r)) ≤ ENNReal.ofReal (eval 3 q.form (coord 2 r) / 10000000) := by
    filter_upwards [coord_barycentric 2,uniform_inside 2] with r hr hr'
    exact row_majorant hc ht hr hr'.1
  have hn : 0 ≤ᵐ[uniform 2] (fun r => eval 3 q.form (coord 2 r) / 10000000) :=
    he.mono fun _ hh => hh.1
  rw [← (cubic_mean q).2,← integral_div,
    ofReal_integral_eq_lintegral_ofReal ((cubic_mean q).1.div_const _) hn]
  exact ⟨integral_nonneg_of_ae hn,lintegral_mono_ae (he.mono fun _ hh => hh.2)⟩

end SpectralChen.Endpoint.Upper
end
end

-- CubatureUpperWitness.lean
section
namespace SpectralChen.Endpoint.Upper

def positive (i j : ℕ) : Cubic :=
  (([
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,24635415,47128014,23694848,53160632,51741811,29497668⟩,
     ⟨0,0,0,0,23694848,47128014,24635415,51741811,53160632,29497668⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨147426,29012220,57630114,29508535,27781380,95426374,67932017,42883986,62993171,19768990⟩,
     ⟨29497668,87039916,87039916,29497668,97222373,192115172,97222373,106773271,106773271,39663547⟩,
     ⟨29508535,57630114,29012220,147426,67932017,95426374,27781380,62993171,42883986,19768990⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,21500347,40042369,19675864,21597063,78956529,55931784,40009418,55802081,19682635⟩,
     ⟨19665112,77979107,96847681,39663547,74618457,181772163,109270652,89001400,105986966,35256486⟩,
     ⟨39663547,96847681,77979107,19665112,109270652,181772163,74618457,105986966,89001400,35256486⟩,
     ⟨19675864,40042369,21500347,0,55931784,78956529,21597063,55802081,40009418,19682635⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨147426,27781380,42883986,19768990,29012220,95426374,62993171,57630114,67932017,29508535⟩,
     ⟨19665112,74618457,89001400,35256486,77979107,181772163,105986966,96847681,109270652,39663547⟩,
     ⟨35256486,102879961,102926193,35256486,102926193,202155235,102879961,102879961,102926193,35256486⟩,
     ⟨35256486,89001400,74618457,19665112,105986966,181772163,77979107,109270652,96847681,39663547⟩,
     ⟨19768990,42883986,27781380,147426,62993171,95426374,29012220,67932017,57630114,29508535⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,24635415,53160632,29497668,0,47128014,51741811,0,23694848,0⟩,
     ⟨29497668,97222373,106773271,39663547,87039916,192115172,106773271,87039916,97222373,29497668⟩,
     ⟨39663547,109270652,105986966,35256486,96847681,181772163,89001400,77979107,74618457,19665112⟩,
     ⟨35256486,105986966,109270652,39663547,89001400,181772163,96847681,74618457,77979107,19665112⟩,
     ⟨39663547,106773271,97222373,29497668,106773271,192115172,87039916,97222373,87039916,29497668⟩,
     ⟨29497668,53160632,24635415,0,51741811,47128014,0,23694848,0,0⟩],
    [⟨0,23694848,51741811,29497668,0,47128014,53160632,0,24635415,0⟩,
     ⟨29508535,67932017,62993171,19768990,57630114,95426374,42883986,29012220,27781380,147426⟩,
     ⟨19682635,55802081,55931784,19675864,40009418,78956529,40042369,21597063,21500347,0⟩,
     ⟨19768990,62993171,67932017,29508535,42883986,95426374,57630114,27781380,29012220,147426⟩,
     ⟨29497668,51741811,23694848,0,53160632,47128014,0,24635415,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩]
  ] : List (List Cubic)).getD i []).getD j ⟨0,0,0,0,0,0,0,0,0,0⟩

def negative (i j : ℕ) : Cubic :=
  (([
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨29497668,57892564,28641360,0,53259678,49430532,0,24581390,0,0⟩,
     ⟨29497668,87039916,87039916,29497668,51741811,103764339,51741811,23694848,23694848,0⟩,
     ⟨0,28641360,57892564,29497668,0,49430532,53259678,0,24581390,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨19667773,40303255,21459823,7505,43367034,42909803,0,27363824,0,219007⟩,
     ⟨39663547,96895304,77915383,19665112,106778136,168019533,62690494,97217919,68261851,29497668⟩,
     ⟨19665112,77915383,96895304,39663547,62690494,168019533,106778136,68261851,97217919,29497668⟩,
     ⟨7505,21459823,40303255,19667773,0,42909803,43367034,0,27363824,219007⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨19667773,43367034,27363824,219007,40303255,42909803,0,21459823,0,7505⟩,
     ⟨35256486,89025142,74574097,19673482,89038798,145080498,55925296,74569837,55813849,19674286⟩,
     ⟨35256486,102903077,102903077,35256486,105875069,209500115,105875069,109380035,109380035,39663547⟩,
     ⟨19674286,74569837,89038798,35256486,55813849,145080498,89025142,55925296,74574097,19673482⟩,
     ⟨219007,27363824,43367034,19667773,0,42909803,40303255,0,21459823,7505⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨29497668,53259678,24581390,0,57892564,49430532,0,28641360,0,0⟩,
     ⟨39663547,106778136,97217919,29497668,96895304,168019533,68261851,77915383,62690494,19665112⟩,
     ⟨35256486,105875069,109380035,39663547,102903077,209500115,109380035,102903077,105875069,35256486⟩,
     ⟨39663547,109380035,105875069,35256486,109380035,209500115,102903077,105875069,102903077,35256486⟩,
     ⟨29497668,97217919,106778136,39663547,68261851,168019533,96895304,62690494,77915383,19665112⟩,
     ⟨0,24581390,53259678,29497668,0,49430532,57892564,0,28641360,0⟩],
    [⟨29497668,51741811,23694848,0,87039916,103764339,23694848,87039916,51741811,29497668⟩,
     ⟨19665112,62690494,68261851,29497668,77915383,168019533,97217919,96895304,106778136,39663547⟩,
     ⟨19674286,55813849,55925296,19673482,74569837,145080498,74574097,89038798,89025142,35256486⟩,
     ⟨29497668,68261851,62690494,19665112,97217919,168019533,77915383,106778136,96895304,39663547⟩,
     ⟨0,23694848,51741811,29497668,23694848,103764339,87039916,51741811,87039916,29497668⟩],
    [⟨0,0,0,0,28641360,49430532,24581390,57892564,53259678,29497668⟩,
     ⟨7505,0,0,219007,21459823,42909803,27363824,40303255,43367034,19667773⟩,
     ⟨219007,0,0,7505,27363824,42909803,21459823,43367034,40303255,19667773⟩,
     ⟨0,0,0,0,24581390,49430532,28641360,53259678,57892564,29497668⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩]
  ] : List (List Cubic)).getD i []).getD j ⟨0,0,0,0,0,0,0,0,0,0⟩

theorem positive_checked : ∀ i : Fin 10, ∀ j : Fin (10-i.val),
    test (up i.val j.val) (positive i.val j.val) := by decide +kernel

theorem negative_checked : ∀ i : Fin 10, ∀ j : Fin (9-i.val),
    test (down i.val j.val) (negative i.val j.val) := by decide +kernel

def row (n : ℕ) (f : ℕ → ℤ) := ((List.range n).map f).sum

def total := row 10 (fun i => row (10-i) (fun j => (positive i j).score) +
    row (9-i) (fun j => (negative i j).score))

theorem total_eq : total = 60786996544 := by decide +kernel

end SpectralChen.Endpoint.Upper
end
