import Conjectures.Goldbach.ZwsSpectral.CubatureSortGroup

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- CubatureInteger.lean
section
namespace SpectralChen.Endpoint.Mesh
open Cubature Shape Wave

noncomputable section

theorem Dpos : (0:ℝ) < D := by norm_num [D]
theorem Spos : (0:ℝ) < scale := by norm_num [scale]
theorem decomp : (10:ℤ) * lo = D := by decide
theorem lo_eq : (lo:ℝ) / D = a := by norm_num [lo,D,a]
theorem hi_eq : (hi:ℝ) / D = b₀ := by norm_num [hi,D,b₀]

def P.real (p : P) : Triple := (p.x / (D:ℝ),p.y / (D:ℝ),p.z / (D:ℝ))

def T.atV (v : T) : Vert → P := ![v.a,v.b,v.c,v.d]
def T.real (v : T) (i : Vert) := (v.atV i).real

theorem T.at_all (v : T) (f : P → Bool) (h : v.all f = true) (i : Vert) :
    f (v.atV i) = true := by
  simp only [T.all,Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

theorem T.sum_eq (v : T) (f : P → ℤ) :
    (v.sum f : ℝ) = ∑ i, (f (v.atV i) : ℝ) := by
  simp [T.sum,T.atV,Fin.sum_univ_succ,add_assoc]

def Plane.real (f : Plane) (p : Triple) :=
  f.x * (p.1 * D) + f.y * (p.2.1 * D) + f.z * (p.2.2 * D) + f.d

theorem Plane.real_eval (f : Plane) (p : P) :
    f.real p.real = f.eval p := by
  simp only [Plane.real,P.real,div_mul_cancel₀ _ Dpos.ne',Plane.eval]
  push_cast
  rfl

theorem Plane.neg_eq (f : Plane) (p : Triple) : f.neg.real p = - f.real p := by
  simp only [Plane.neg,Plane.real,Int.cast_neg]
  ring

theorem Plane.linear (f : Plane) (v : Vert → Triple) : linearOn v f.real := by
  have hx : linearOn v (fun p => p.1) := fun _ _ => rfl
  have hy : linearOn v (fun p => p.2.1) := fun _ _ => rfl
  have hz : linearOn v (fun p => p.2.2) := fun _ _ => rfl
  unfold Plane.real
  simp only [mul_comm _ (D:ℝ)]
  exact ((((hx.scale D).scale _).add ((hy.scale D).scale _)).add
    ((hz.scale D).scale _)).add (linearOn.const _)

theorem T.weak {v : T} {f : Plane} (h : v.fits f = true) (i : Vert) :
    0 ≤ f.eval (v.atV i) := by
  rw [T.fits,Bool.and_eq_true] at h
  exact of_decide_eq_true (v.at_all _ h.1 i)

theorem T.strict {v : T} {f : Plane} (h : v.fits f = true) :
    ∃ i, 0 < f.eval (v.atV i) := by
  rw [T.fits,Bool.and_eq_true] at h
  have hp : 0 < v.sum f.eval := of_decide_eq_true h.2
  have hp' : (0:ℝ) < v.sum f.eval := by exact_mod_cast hp
  rw [T.sum_eq] at hp'
  by_contra! hn
  exact hp'.not_ge (Finset.sum_nonpos (fun i _ => by exact_mod_cast hn i))

theorem T.interior {v : T} {f : Plane} (h : v.fits f = true)
    {l : Vert → ℝ} (hl : Barycentric l) (hp : ∀ i, 0 < l i) :
    0 < f.real (point v.real l) := by
  obtain ⟨i,hi⟩ := T.strict h
  rw [f.linear _ l hl]
  simp only [T.real,Plane.real_eval]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hl.nonneg j)
    (by dsimp; exact_mod_cast T.weak h j)) ⟨i,Finset.mem_univ _,mul_pos (hp i) (by dsimp; exact_mod_cast hi)⟩

structure Ordered (p : P) : Prop where
  xy : p.x ≤ p.y
  yz : p.y ≤ p.z
  total : p.x + p.y + p.z ≤ D

structure Domain (v : T) : Prop where
  ordered : ∀ i, Ordered (v.atV i)
  positive : ∃ i, 0 < (v.atV i).rem

theorem domain {v : T} (h : boundaries.all v.fits = true) : Domain v := by
  simp only [boundaries,List.all_cons,Bool.and_eq_true] at h
  refine ⟨fun i => ?_,?_⟩
  · have hx := T.weak h.2.1 i
    have hy := T.weak h.2.2.1 i
    have hz := T.weak h.2.2.2.1 i
    simp only [Plane.eval] at hx hy hz
    constructor <;> omega
  · obtain ⟨i,hi⟩ := T.strict h.2.2.2.1
    refine ⟨i,?_⟩
    simp only [Plane.eval] at hi
    unfold P.rem
    omega

theorem Ordered.len_eq {p : P} (h : Ordered p) :
    len p.real = p.rem / (D:ℝ) := by
  simp only [len,Cubature.residual,P.real,P.rem,Nat.cast_sub h.total,Nat.cast_add]
  have hd := Dpos.ne'
  field_simp
  ring

theorem Domain.lengths {v : T} (h : Domain v) (i : Vert) : 0 ≤ len (v.real i) := by
  rw [T.real,(h.ordered i).len_eq]
  exact div_nonneg (by positivity) Dpos.le

theorem Domain.interior {v : T} (h : Domain v) : ∃ i, 0 < len (v.real i) := by
  obtain ⟨i,hi⟩ := h.positive
  refine ⟨i,?_⟩
  rw [T.real,(h.ordered i).len_eq]
  exact div_pos (by exact_mod_cast hi) Dpos

end
end SpectralChen.Endpoint.Mesh
end

-- CubatureReading.lean
section
noncomputable section
namespace SpectralChen.Endpoint.Mesh
open Shape Cubature Wave

private theorem min_eq (x y : ℕ) : x - (x-y) = min x y := by omega

private theorem pos_cast (x y : ℕ) :
    ((x-y : ℕ):ℝ) / D = max ((x:ℝ)/D - (y:ℝ)/D) 0 := by
  rw [← sub_div]
  rcases le_total y x with h|h
  · rw [Nat.cast_sub h,max_eq_left (div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) Dpos.le)]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h)) Dpos.le)]

private theorem min_cast (x y : ℕ) :
    ((x - (x-y) : ℕ):ℝ) / D = min ((x:ℝ)/D) ((y:ℝ)/D) := by
  rw [min_eq]
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) Dpos.le)]
  · rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h) Dpos.le)]

theorem clip_eq {p : P} (h : Ordered p) (t : ℕ) (j : Mask) :
    (p.clip t j:ℝ) / D = clipped (t / (D:ℝ)) j p.real := by
  have he (b : Bool) (n : ℕ) : ((if b then n else 0 : ℕ):ℝ) =
      if b then (n:ℝ) else 0 := by cases b <;> simp
  have hf (b : Bool) (n : ℝ) : (if b then n else 0) / D =
      if b then n / D else 0 := by cases b <;> simp
  rw [P.clip,min_cast,pos_cast,clipped,cut,h.len_eq]
  simp only [P.offset,Nat.cast_add,he,add_div,hf,shifted,P.real]
  congr 2
  ring

theorem alt_eq (f : Mask → ℤ) :
    (alt f : ℝ) / D = ∑ i, weight i * ((f i : ℝ) / D) := by
  simp only [alt,Mask,Fintype.sum_prod_type,Fintype.sum_bool,weight,Bool.false_eq_true,
    ite_true,ite_false]
  push_cast
  ring

theorem mass_eval {p : P} (h : Ordered p) (t : ℕ) :
    (p.M t : ℝ) / D = m (t / (D:ℝ)) p.real := by
  rw [P.M,alt_eq]
  simp only [Int.cast_natCast,clip_eq h]
  rfl

theorem cross_eval {p : P} (h : Ordered p) (t u : ℕ) :
    (p.G t u : ℝ) / D = G (t / (D:ℝ)) (u / (D:ℝ)) p.real := by
  rw [P.G,alt_eq]
  simp only [alt_eq,Int.cast_natCast,min_cast,clip_eq h,Finset.mul_sum,← mul_assoc]
  rfl

theorem reflected_eval {p : P} (h : Ordered p) (t u : ℕ) :
    (p.R t u : ℝ) / D = R (t / (D:ℝ)) (u / (D:ℝ)) p.real := by
  rw [P.R,alt_eq]
  simp only [alt_eq,Int.cast_natCast,pos_cast,Nat.cast_add,add_div,
    clip_eq h,← h.len_eq,Finset.mul_sum,← mul_assoc]
  rfl

end SpectralChen.Endpoint.Mesh
end
end

-- CubatureRounding.lean
section
noncomputable section
namespace SpectralChen.Endpoint.Mesh
open Cubature Wave

private theorem roundup (n d : ℕ) (h : 0 < d) :
    n ≤ ((n + (d-1))/d)*d := by
  have hp := Nat.mod_lt (n+(d-1)) h
  have he := Nat.mod_add_div (n+(d-1)) d
  rw [mul_comm]
  omega

theorem term {x y : ℕ} (h : x+y < D) :
    0 < 1 - (x:ℝ)/D ∧ 0 < 1 - (x:ℝ)/D - (y:ℝ)/D ∧
    1 / ((1 - (x:ℝ)/D)*(1 - (x:ℝ)/D - (y:ℝ)/D)) ≤ P.term x y / (scale:ℝ) := by
  have h₁ : x < D := by omega
  have e₁ : 1 - (x:ℝ)/D = ((D-x:ℕ):ℝ)/D := by
    rw [Nat.cast_sub h₁.le,sub_div,div_self Dpos.ne']
  have e₂ : 1 - (x:ℝ)/D - (y:ℝ)/D = ((D-(x+y):ℕ):ℝ)/D := by
    rw [Nat.cast_sub h.le,Nat.cast_add,sub_div,div_self Dpos.ne',add_div,sub_add_eq_sub_sub]
  have hx : (0:ℝ) < ((D-x:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h₁
  have hy : (0:ℝ) < ((D-(x+y):ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h
  rw [e₂,e₁]
  refine ⟨div_pos hx Dpos,div_pos hy Dpos,?_⟩
  have ht : (D:ℝ)*D*scale ≤ P.term x y * (((D-x:ℕ):ℝ)*((D-(x+y):ℕ):ℝ)) := by
    exact_mod_cast roundup (D*D*scale) ((D-x)*(D-(x+y)))
      (Nat.mul_pos (Nat.sub_pos_of_lt h₁) (Nat.sub_pos_of_lt h))
  have hd := Dpos
  have hs := Spos
  field_simp
  linarith only [ht]

theorem rounding {p : P} (h : Ordered p) (hp : p.y + p.z < D) :
    safe p.real ∧ W p.real ≤ p.w / (scale:ℝ) := by
  obtain ⟨hxy,hyz,_⟩ := h
  have xy := term (show p.x+p.y < D by omega)
  have xz := term (show p.x+p.z < D by omega)
  have yx := term (show p.y+p.x < D by omega)
  have yz := term hp
  have zx := term (show p.z+p.x < D by omega)
  have zy := term (show p.z+p.y < D by omega)
  constructor
  · intro i
    fin_cases i
    · exact ⟨xy.1,xy.2.1⟩
    · exact ⟨yx.1,yx.2.1⟩
    · exact ⟨xz.1,xz.2.1⟩
    · exact ⟨zx.1,zx.2.1⟩
    · exact ⟨yz.1,yz.2.1⟩
    · exact ⟨zy.1,zy.2.1⟩
  simp only [P.w,Int.cast_add,Int.cast_natCast,Nat.cast_add,add_div]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add xy.2.2 yx.2.2) xz.2.2) zx.2.2) yz.2.2) zy.2.2

def T.wt (v : T) (i : Vert) := (v.atV i).w / (scale:ℝ)

theorem regular {v : T} (hv : Domain v) (ha : AffineData v.real)
    (h : v.all (fun p => decide (p.y + p.z < D)) = true) :
    Active v.real v.wt := by
  have he (i : Vert) := rounding (hv.ordered i) (of_decide_eq_true (v.at_all _ h i))
  exact ⟨ha,fun i => (he i).1,fun i => (he i).2,hv.lengths,hv.interior⟩

end SpectralChen.Endpoint.Mesh
end
end

-- CubatureBalance.lean
section
noncomputable section
namespace SpectralChen.Endpoint.Mesh
open Shape Cubature Wave

structure Balance (v : T) (w : P → ℤ) (l : Vert → ℝ) (e : ℝ) : Prop where
  bary : Barycentric l
  pos : 0 < e
  matching : ∀ i, (w (v.atV i):ℝ) = l i * e

variable {v : T} {w : P → ℤ} {l : Vert → ℝ} {e : ℝ}

theorem Balance.read (b : Balance v w l e) (f : P → ℤ) (g : Triple → ℝ)
    (h : linearOn v.real g) (he : ∀ i, (f (v.atV i):ℝ) / D = g (v.real i)) :
    ((v.sum (fun p => w p * f p)):ℝ) = D * e * g (point v.real l) := by
  rw [T.sum_eq,h _ b.bary,blend,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul,b.matching,← he]
  have hd := Dpos.ne'
  field_simp

theorem Balance.length (b : Balance v w l e) (hv : Domain v) :
    (v.length w : ℝ) = D * e * len (point v.real l) := by
  apply b.read (fun p => p.rem) len linear_length
  intro i
  rw [Int.cast_natCast,T.real,(hv.ordered i).len_eq]

theorem Balance.mass (b : Balance v w l e) (hv : Domain v)
    {t : ℕ} {u : ℝ} (ht : t / (D:ℝ) = u) (ha : linearOn v.real (m u)) :
    (v.mass w t : ℝ) = D * e * m u (point v.real l) := by
  subst u
  exact b.read (fun p => p.M t) _ ha (fun i => mass_eval (hv.ordered i) t)

theorem Balance.cross (b : Balance v w l e) (hv : Domain v)
    {t u : ℕ} {x y : ℝ} (ht : t / (D:ℝ) = x) (hu : u / (D:ℝ) = y)
    (ha : linearOn v.real (G x y)) :
    (v.cross w t u : ℝ) = D * e * G x y (point v.real l) := by
  subst x y
  exact b.read (fun p => p.G t u) _ ha (fun i => cross_eval (hv.ordered i) t u)

theorem Balance.reflected (b : Balance v w l e) (hv : Domain v)
    {t u : ℕ} {x y : ℝ} (ht : t / (D:ℝ) = x) (hu : u / (D:ℝ) = y)
    (ha : linearOn v.real (R x y)) :
    (v.reflected w t u : ℝ) = D * e * R x y (point v.real l) := by
  subst x y
  exact b.read (fun p => p.R t u) _ ha (fun i => reflected_eval (hv.ordered i) t u)

theorem central (v : T) : Balance v (fun _ => 1) center 4 :=
  ⟨center_coords,by norm_num,fun _ => by norm_num [center]⟩

theorem skipped (hv : Domain v) (ha : AffineData v.real) {t : ℕ}
    (ht : t = lo ∨ t = hi) (he : v.skip t) : Part.Vanish .full v.real center := by
  have hh : t / (D:ℝ) = a ∨ t / (D:ℝ) = b₀ := by
    rcases ht with rfl|rfl
    · exact Or.inl lo_eq
    · exact Or.inr hi_eq
  obtain ⟨hG,hM⟩ := Part.affine .full hh ha
  refine ⟨_,hh,?_⟩
  have hs := T.skip.eq_def v t
  rw [hs] at he
  have hr := congrArg (Int.cast (R := ℝ)) he
  simp only [Int.cast_mul,(central v).length hv,
    (central v).mass hv (t:=t) rfl hM,(central v).cross hv (t:=t) (u:=t) rfl rfl hG] at hr
  have hn : 0 < len (point v.real center) := by
    obtain ⟨i,hi⟩ := hv.interior
    rw [linear_length _ center_coords]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (center_coords.nonneg j) (hv.lengths j))
      ⟨i, Finset.mem_univ _,mul_pos (by norm_num [center]) hi⟩
  simp only [Part.diag,Part.quad,Part.avg,Cubature.gram]
  apply sub_eq_zero.mpr
  rw [eq_div_iff hn.ne']
  apply mul_left_cancel₀ (show (D:ℝ)^2*16 ≠ 0 by have := Dpos; positivity)
  linarith only [hr]

def T.factor (v : T) : ℝ := (∑ j, weights v.wt j) * scale

theorem centered (h : Active v.real v.wt) :
    Balance v v.cent (centroid v.wt) v.factor := by
  have hp (i) : 0 < weights v.wt i := add_pos (h.w_pos i) (Finset.sum_pos (fun j _ => h.w_pos j) Finset.univ_nonempty)
  have hq := Finset.sum_pos (s := Finset.univ) (fun i _ => hp i) Finset.univ_nonempty
  refine ⟨centroid_barycentric h.w_pos,mul_pos hq Spos,fun i => ?_⟩
  rw [centroid,T.factor,← mul_assoc,div_mul_cancel₀ _ hq.ne',T.cent,Int.cast_add,T.sum_eq]
  simp only [weights,T.wt,← Finset.sum_div,← add_div,div_mul_cancel₀ _ Spos.ne']

end SpectralChen.Endpoint.Mesh
end
end

-- CubatureSlabs.lean
section
noncomputable section
namespace SpectralChen.Endpoint.Mesh
open Cubature Shape Wave

variable {v : T}

def Fixed (v : T) (x y z : ℤ) :=
  ∀ n : ℤ, Uncut v.real (fun p => x*p.1 + y*p.2.1 + z*p.2.2) (fun _ => n*a)

theorem fixed_neg {x y z : ℤ} (h : Fixed v x y z) : Fixed v (-x) (-y) (-z) := by
  intro n
  rcases h (-n) with h|h
  · right; intro i; specialize h i; push_cast at *; linarith only [h]
  · left; intro i; specialize h i; push_cast at *; linarith only [h]

theorem slab_fixed {x y z : ℤ} (h : v.slab x y z = true) : Fixed v x y z := by
  let f : Plane := ⟨x,y,z,0⟩
  let b := v.sum f.eval / (4 * (lo:ℤ))
  have hr (i) : b * lo ≤ f.eval (v.atV i) ∧ f.eval (v.atV i) ≤ b * lo + lo :=
    of_decide_eq_true (T.at_all v (fun p => decide (b * lo ≤ f.eval p ∧ f.eval p ≤ b * lo + lo)) h i)
  have he (i) : x * (v.real i).1 + y * (v.real i).2.1 + z * (v.real i).2.2 =
      (f.eval (v.atV i) : ℝ) / D := by
    simp only [T.real,P.real,f,Plane.eval,add_zero]
    push_cast
    ring
  intro n
  rcases le_or_gt n b with hn|hn
  · right
    intro i
    dsimp only
    rw [he,← lo_eq,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ Dpos.le
    exact_mod_cast (mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg lo)).trans (hr i).1
  · left
    intro i
    dsimp only
    rw [he,← lo_eq,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ Dpos.le
    have hp := mul_le_mul_of_nonneg_right (show b+1 ≤ n by omega) (Int.natCast_nonneg lo)
    rw [add_mul,one_mul] at hp
    exact_mod_cast (hr i).2.trans hp

def Digit (x : ℤ) := x = -1 ∨ x = 0 ∨ x = 1

private theorem classify (F : ℤ → ℤ → ℤ → Prop)
    (inv : ∀ x y z, F x y z → F (-x) (-y) (-z)) (h₀ : F 0 0 0)
    (h₁ : F 1 0 0)
    (h₂ : F 0 1 0)
    (h₃ : F 0 0 1)
    (h₄ : F 1 1 0)
    (h₅ : F 1 (-1) 0)
    (h₆ : F 1 0 1)
    (h₇ : F 1 0 (-1))
    (h₈ : F 0 1 1)
    (h₉ : F 0 1 (-1))
    (ha : F 1 1 1)
    (hb : F 1 1 (-1))
    (hc : F 1 (-1) 1)
    (hd : F 1 (-1) (-1))
    {x y z : ℤ} (hx : Digit x) (hy : Digit y) (hz : Digit z) : F x y z := by
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl
  · simpa only [neg_zero, neg_neg] using inv _ _ _ ha
  · simpa only [neg_zero, neg_neg] using inv _ _ _ h₄
  · simpa only [neg_zero, neg_neg] using inv _ _ _ hb
  · simpa only [neg_zero, neg_neg] using inv _ _ _ h₆
  · simpa only [neg_zero, neg_neg] using inv _ _ _ h₁
  · simpa only [neg_zero, neg_neg] using inv _ _ _ h₇
  · simpa only [neg_zero, neg_neg] using inv _ _ _ hc
  · simpa only [neg_zero, neg_neg] using inv _ _ _ h₅
  · simpa only [neg_zero, neg_neg] using inv _ _ _ hd
  · simpa only [neg_zero, neg_neg] using inv _ _ _ h₈
  · simpa only [neg_zero, neg_neg] using inv _ _ _ h₂
  · simpa only [neg_zero, neg_neg] using inv _ _ _ h₉
  · simpa only [neg_zero, neg_neg] using inv _ _ _ h₃
  · exact h₀
  · exact h₃
  · exact h₉
  · exact h₂
  · exact h₈
  · exact hd
  · exact h₅
  · exact hc
  · exact h₇
  · exact h₁
  · exact h₆
  · exact hb
  · exact h₄
  · exact ha

theorem aligned_fixed (h : v.aligned = true) {x y z : ℤ}
    (hx : Digit x) (hy : Digit y) (hz : Digit z) : Fixed v x y z := by
  simp only [T.aligned,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩,ha⟩,hb⟩,hc⟩,hd⟩ := h
  have h₀ : Fixed v 0 0 0 := by
    intro n
    simp only [Uncut,Int.cast_zero,zero_mul,add_zero]
    exact (le_total 0 ((n:ℝ)*a)).imp (fun h _ => h) (fun h _ => h)
  exact classify (Fixed v) (fun _ _ _ => fixed_neg) h₀
    (@slab_fixed v 1 0 0 h₁)
    (@slab_fixed v 0 1 0 h₂)
    (@slab_fixed v 0 0 1 h₃)
    (@slab_fixed v 1 1 0 h₄)
    (@slab_fixed v 1 (-1) 0 h₅)
    (@slab_fixed v 1 0 1 h₆)
    (@slab_fixed v 1 0 (-1) h₇)
    (@slab_fixed v 0 1 1 h₈)
    (@slab_fixed v 0 1 (-1) h₉)
    (@slab_fixed v 1 1 1 ha)
    (@slab_fixed v 1 1 (-1) hb)
    (@slab_fixed v 1 (-1) 1 hc)
    (@slab_fixed v 1 (-1) (-1) hd) hx hy hz

def digit (x : Bool) : ℤ := if x then 1 else 0

theorem digit_sub (x y : Bool) : Digit (digit x - digit y) := by
  unfold Digit
  cases x <;> cases y <;> decide

theorem threshold_eq (x : Mask) (p : Triple) (t : ℝ) :
    threshold t x p = t - (digit x.1 * p.1 + digit x.2.1 * p.2.1 + digit x.2.2 * p.2.2) := by
  have he (b : Bool) (u : ℝ) : (if b then u else 0) = digit b * u := by
    cases b <;> simp [digit]
  simp only [threshold,shifted,he]
  ring

theorem cmp (h : v.aligned = true) (x y : Mask) (t u : ℤ) :
    Uncut v.real (threshold (t*a) x) (threshold (u*a) y) := by
  obtain h₁|h₁ := aligned_fixed h (digit_sub x.1 y.1) (digit_sub x.2.1 y.2.1)
    (digit_sub x.2.2 y.2.2) (t-u)
  · right; intro i; specialize h₁ i; rw [threshold_eq,threshold_eq]; push_cast at h₁; linarith only [h₁]
  · left; intro i; specialize h₁ i; rw [threshold_eq,threshold_eq]; push_cast at h₁; linarith only [h₁]

theorem empty_eq : threshold ((0:ℤ)*a) (false,false,false) = fun _ => 0 := by
  ext; simp [threshold,shifted]

theorem full_eq : threshold ((10:ℤ)*a) (true,true,true) = len := by
  ext; norm_num [threshold,shifted,a,len,Cubature.residual]

theorem cuts (h : v.aligned = true) (hv : Domain v) (t : ℤ) :
    cutsChecked v.real (t*a) := by
  intro i
  have h₁ := cmp h i (false,false,false) t 0
  have h₂ := cmp h (true,true,true) i 10 t
  rw [empty_eq] at h₁
  rw [full_eq] at h₂
  refine ⟨h₁,?_⟩
  rcases h₂ with h₂|h₂
  · left; exact fun j => le_max_of_le_left (h₂ j)
  · right; exact fun j => max_le (h₂ j) (hv.lengths j)

theorem compare_clip (h : v.aligned = true) (t u : ℤ) (i j : Mask) :
    Uncut v.real (clipped (t*a) i) (clipped (u*a) j) := by
  rcases cmp h i j t u with e|e
  · left; exact fun l => min_le_min le_rfl (max_le_max (e l) le_rfl)
  · right; exact fun l => min_le_min le_rfl (max_le_max (e l) le_rfl)

def flip (i : Mask) : Mask := (!i.1,!i.2.1,!i.2.2)

theorem flipped (t : ℤ) (i : Mask) (p : Triple) :
    threshold ((↑(10-t:ℤ):ℝ)*a) (flip i) p = len p - threshold (t*a) i p := by
  rcases i with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;>
    simp [threshold,flip,shifted,len,Cubature.residual,a] <;> ring

theorem mirror {s t : ℝ} (hs : 0 ≤ s) :
    min s (max (s-t) 0) = s - min s (max t 0) := by
  rcases le_total t 0 with ht|ht
  · rw [max_eq_right ht,min_eq_right hs,min_eq_left (le_max_of_le_left (by linarith)),sub_zero]
  rw [max_eq_left ht]
  rcases le_total s t with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),min_eq_right hs,min_eq_left h,sub_self]
  rw [max_eq_left (sub_nonneg.mpr h),min_eq_right (by linarith),min_eq_right h]

theorem pairs (h : v.aligned = true) (hv : Domain v) (t u : ℤ) :
    pairChecked v.real (t*a) (u*a) := by
  intro i j
  refine ⟨compare_clip h t u i j,?_⟩
  have he (l) : clipped ((↑(10-u:ℤ):ℝ)*a) (flip j) (v.real l) =
      len (v.real l) - clipped (u*a) j (v.real l) := by
    change min _ (max (threshold _ _ _) _) = _
    rw [flipped,mirror (hv.lengths l)]
    rfl
  rcases compare_clip h t (10-u) i (flip j) with c|c
  · left; intro l; specialize c l; rw [he] at c; linarith only [c]
  · right; intro l; specialize c l; rw [he] at c; linarith only [c]

theorem affinity (h : v.aligned = true) (hv : Domain v) : AffineData v.real := by
  have ha : (↑(1:ℤ):ℝ)*a = a := by simp
  have hb : (↑(4:ℤ):ℝ)*a = b₀ := by norm_num [a,b₀]
  apply VertexChecks.affine
  exact ⟨by simpa only [ha] using cuts h hv 1,by simpa only [hb] using cuts h hv 4,
    by simpa only [ha] using pairs h hv 1 1,by simpa only [ha,hb] using pairs h hv 1 4,
    by simpa only [hb] using pairs h hv 4 4⟩

end SpectralChen.Endpoint.Mesh
end
end

-- CubatureTangent.lean
section
noncomputable section
namespace SpectralChen.Endpoint.Mesh
open Cubature Wave Shape

def param (k : ℕ) := (k:ℝ)/K

theorem param_pos {k : ℕ} (hk : 0 < k) : 0 < param k :=
  div_pos (by exact_mod_cast hk) (by norm_num [K])

theorem u_param {k : ℕ} (hk : 0 < k) :
    U (param k) = (uTop k : ℝ) / uBot k := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  norm_num [U,param,tangentU,uTop,uBot,K,limitRatio,c]
  field_simp
  ring

theorem h_param {k : ℕ} (hk : 0 < k) :
    H (param k) = (hTop k : ℝ) / hBot k := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  norm_num [H,param,tangentH,hTop,hBot,K,limitRatio,c]
  field_simp
  ring

theorem up_bound (n d : ℤ) (h : 0 < (d:ℝ)) : (n:ℝ)/d ≤ up n d := by
  rw [div_le_iff₀ h,up]
  have hd : 0 < d := by exact_mod_cast h
  have hr := Int.emod_nonneg (-n) hd.ne'
  have he := Int.emod_add_mul_ediv (-n) d
  exact_mod_cast (show n ≤ -(-n/d) * d by rw [neg_mul,mul_comm]; omega)

theorem ratio_eq (r t x y z d e s f g : ℝ)
    (hd : 0 < d) (he : 0 < e) (hs : 0 < s) (hf : 0 < f) (hg : 0 < g) :
    e / 20 * (r / f * ((t/g)^2 * (5*x/(s*d*e)) + 2*(t/g)*(5*y/(s*d*e)) + 5*z/(s*d*e))) =
    (r * (t*t*x + 2*t*g*y + g*g*z)) / (f*g*g*4*s*d) := by
  field_simp
  ring

theorem support_bound {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e)
    {s : ℤ} (hs : 0 < (s:ℝ)) (q : ℕ → ℕ → ℤ) (Q : ℝ → ℝ → ℝ)
    (haa : Q a a = 5 * (q lo lo:ℝ) / (s*D*e))
    (hab : Q a b₀ = 5 * (q lo hi:ℝ) / (s*D*e))
    (hbb : Q b₀ b₀ = 5 * (q hi hi:ℝ) / (s*D*e)) :
    e / 20 * supportAt limitRatio b₀ (param k) Q ≤
      (up (numer k q) (denom k s):ℝ) := by
  have h₁ : 0 < (hBot k:ℝ) := by
    norm_num [hBot,K]
    positivity
  have h₂ : 0 < (uBot k:ℝ) := by
    norm_num [uBot,K]
    positivity
  have hd : 0 < (denom k s:ℝ) := by
    simp only [denom,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    have := Dpos
    positivity
  apply le_trans _ (up_bound _ _ hd)
  unfold supportAt
  rw [show tangentH limitRatio _ = _ from h_param hk,
    show tangentU limitRatio _ = _ from u_param hk,haa,hab,hbb]
  simp only [numer,denom,Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast]
  exact (ratio_eq _ _ _ _ _ _ _ _ _ _ Dpos he hs h₁ h₂).le

end SpectralChen.Endpoint.Mesh
end
end

-- CubatureLeaf.lean
section
noncomputable section
namespace SpectralChen.Endpoint.Mesh
open Cubature Shape Wave

variable {v : T}

def T.mid (v : T) := point v.real (centroid v.wt)

theorem mid_pos (h : Active v.real v.wt) : 0 < len v.mid := by
  have hp (i) : 0 < weights v.wt i := add_pos (h.w_pos i) (Finset.sum_pos (fun j _ => h.w_pos j) Finset.univ_nonempty)
  exact h.positive (centroid_barycentric h.w_pos)
    (fun i => div_pos (hp i) (Finset.sum_pos (fun j _ => hp j) Finset.univ_nonempty))

theorem even_eq (hv : Domain v) (h : Active v.real v.wt)
    {t u : ℕ} {x y : ℝ} (ht : t / (D:ℝ) = x) (hu : u / (D:ℝ) = y)
    (hg : linearOn v.real (G x y)) (hr : linearOn v.real (R x y)) :
    evenTable (len v.mid) v.mid.1 v.mid.2.1 v.mid.2.2 x y =
      5 * (v.even t u:ℝ) / ((v.length v.cent:ℝ)*D*v.factor) := by
  have b := centered h
  change (G x y v.mid - R x y v.mid)/(2*a) = _
  rw [T.even,Int.cast_mul,Int.cast_sub,b.cross hv ht hu hg,b.reflected hv ht hu hr,b.length hv]
  have hs := mid_pos h
  have he := b.pos
  have hd := Dpos
  unfold T.mid at hs ⊢
  unfold a
  field_simp
  ring

theorem odd_eq (hv : Domain v) (h : Active v.real v.wt)
    {t u : ℕ} {x y : ℝ} (ht : t / (D:ℝ) = x) (hu : u / (D:ℝ) = y)
    (hg : linearOn v.real (G x y)) (hr : linearOn v.real (R x y))
    (hm : linearOn v.real (m x)) (hn : linearOn v.real (m y)) :
    oddTable (len v.mid) v.mid.1 v.mid.2.1 v.mid.2.2 x y =
      5 * (v.odd t u:ℝ) / ((v.length v.cent:ℝ)*D*v.factor) := by
  have b := centered h
  change (G x y v.mid + R x y v.mid)/(2*a) - m x v.mid * m y v.mid / (a * len v.mid) = _
  simp only [T.odd,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_ofNat,b.cross hv ht hu hg,
    b.reflected hv ht hu hr,b.length hv,b.mass hv ht hm,b.mass hv hu hn]
  have hs := mid_pos h
  have he := b.pos
  have hd := Dpos
  unfold T.mid at hs ⊢
  unfold a
  field_simp
  ring

theorem leaf_upper (hv : Domain v) (h : Active v.real v.wt)
    {k j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    bound v.real v.wt (param k) (param j) ≤ (v.cap k j:ℝ) / scale := by
  have b := centered h
  have hs : 0 < (v.length v.cent:ℝ) := by
    rw [b.length hv]
    exact mul_pos (mul_pos Dpos b.pos) (mid_pos h)
  have E := support_bound hk b.pos hs v.even
    (evenTable (len v.mid) v.mid.1 v.mid.2.1 v.mid.2.2)
    (even_eq hv h lo_eq lo_eq h.Gaa h.Raa) (even_eq hv h lo_eq hi_eq h.Gab h.Rab)
    (even_eq hv h hi_eq hi_eq h.Gbb h.Rbb)
  have O := support_bound hj b.pos hs v.odd
    (oddTable (len v.mid) v.mid.1 v.mid.2.1 v.mid.2.2)
    (odd_eq hv h lo_eq lo_eq h.Gaa h.Raa h.ma h.ma)
    (odd_eq hv h lo_eq hi_eq h.Gab h.Rab h.ma h.mb)
    (odd_eq hv h hi_eq hi_eq h.Gbb h.Rbb h.mb h.mb)
  rw [le_div_iff₀ Spos,T.cap,Int.cast_add]
  refine le_trans (le_of_eq ?_) (add_le_add E O)
  unfold bound cap T.mid T.factor
  ring

theorem cell_bound {k j : ℕ} {path : List Plane} (h : v.ok path k j = true) :
    CellBound v.real ((v.score k j:ℝ)/scale) := by
  simp only [T.ok,Bool.and_eq_true] at h
  have hv := domain h.1.1.1.2
  have ha := affinity h.1.1.2 hv
  by_cases hk : k = 0
  · simp only [hk,ite_true,decide_eq_true_eq] at h
    exact .skip ha hv.lengths hv.interior (skipped hv ha h.2.2 h.2.1)
      (by simp [T.score,hk])
  simp only [hk,ite_false,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₁ := regular hv ha h.2.2
  have h₂ := Nat.pos_of_ne_zero hk
  simp only [T.score,hk,ite_false]
  exact .active v.wt (param k) (param j) h₁ (.inl (param_pos h₂)) (.inl (param_pos h.2.1))
    (leaf_upper hv h₁ h₂ h.2.1)

end SpectralChen.Endpoint.Mesh
end
end

-- CubaturePacking.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Endpoint.Mesh
open Cubature

theorem T.det_eq (v : T) :
    |(sides v.real).det| = (v.det:ℝ) / (D:ℝ)^3 := by
  rw [Matrix.det_fin_three,
    show sides v.real 0 0 = (v.a.real).1 - (v.d.real).1 from rfl,
    show sides v.real 0 1 = (v.b.real).1 - (v.d.real).1 from rfl,
    show sides v.real 0 2 = (v.c.real).1 - (v.d.real).1 from rfl,
    show sides v.real 1 0 = (v.a.real).2.1 - (v.d.real).2.1 from rfl,
    show sides v.real 1 1 = (v.b.real).2.1 - (v.d.real).2.1 from rfl,
    show sides v.real 1 2 = (v.c.real).2.1 - (v.d.real).2.1 from rfl,
    show sides v.real 2 0 = (v.a.real).2.2 - (v.d.real).2.2 from rfl,
    show sides v.real 2 1 = (v.b.real).2.2 - (v.d.real).2.2 from rfl,
    show sides v.real 2 2 = (v.c.real).2.2 - (v.d.real).2.2 from rfl]
  simp only [T.det,diff,P.real,Nat.cast_natAbs,Int.cast_abs,Int.cast_add,Int.cast_mul,Int.cast_sub,
    Int.cast_natCast]
  rw [← abs_of_pos (show 0 < (D:ℝ)^3 from pow_pos Dpos 3),← abs_div]
  congr 1
  ring

def regionIn : List Plane → Set Triple
  | [] => chamber ∩ region
  | f::l => {p | 0 < f.real p} ∩ regionIn l

theorem measurable_in (l : List Plane) : MeasurableSet (regionIn l) := by
  induction l with
  | nil => exact measurable_chamber.inter measurable_region
  | cons f l ih =>
    have h : Measurable f.real := by unfold Plane.real; fun_prop
    exact (measurableSet_lt measurable_const h).inter ih

variable {v : T}

theorem T.mem_base (h : boundaries.all v.fits = true)
    {l : Vert → ℝ} (hl : Barycentric l) (hp : ∀ i, 0 < l i) :
    point v.real l ∈ regionIn [] := by
  simp only [boundaries,List.all_cons,Bool.and_eq_true] at h
  have hx := T.interior h.1 hl hp
  have hy := T.interior h.2.1 hl hp
  have hz := T.interior h.2.2.1 hl hp
  have hs := T.interior h.2.2.2.1 hl hp
  norm_num [Plane.real,D] at hx hy hz hs
  simp only [regionIn,mem_inter_iff,chamber,region,mem_ofPred,mem_Ioc]
  constructor
  · constructor <;> linarith
  refine ⟨⟨hx,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem T.mem_in (h : boundaries.all v.fits = true)
    {path : List Plane} (hf : path.all v.fits = true)
    {l : Vert → ℝ} (hl : Barycentric l) (hp : ∀ i, 0 < l i) :
    point v.real l ∈ regionIn path := by
  induction path with
  | nil => exact T.mem_base h hl hp
  | cons f path ih =>
    rw [List.all_cons,Bool.and_eq_true] at hf
    exact ⟨T.interior hf.1 hl hp,ih hf.2⟩

def massScale : ℝ := 6 * (D:ℝ)^3

theorem mass_pos : 0 < massScale := mul_pos (by norm_num) (pow_pos Dpos _)

theorem cell_eq (v : T) : cellLaw v.real =
    ENNReal.ofReal (v.det / massScale) • (uniform 3).map (sampleCell v.real) := by
  rw [cellLaw,T.det_eq,massScale,div_div,mul_comm ((D:ℝ)^3)]

theorem cell_pack (h : boundaries.all v.fits = true)
    {path : List Plane} (hf : path.all v.fits = true) (hd : 0 < v.det) :
    cellLaw v.real ≤ volume.restrict (regionIn path) := by
  have he : (sides v.real).det ≠ 0 := by
    rw [← abs_ne_zero,T.det_eq]
    exact (div_pos (by exact_mod_cast hd) (pow_pos Dpos _)).ne'
  have ha : ∀ᵐ p ∂cellLaw v.real, p ∈ regionIn path := by
    rw [cell_eq]
    apply Measure.ae_smul_measure
    apply (ae_map_iff (p := fun x => x ∈ regionIn path)
      (sampleCell_measurable v.real).aemeasurable (measurable_in path)).mpr
    filter_upwards [coord_barycentric 3,uniform_inside 3] with r hr hi
    exact T.mem_in h hf hr hi.1
  exact (Measure.restrict_eq_self_of_ae_mem ha).symm.le.trans
    (Measure.restrict_mono (Subset.refl _) (law_bound he))

end SpectralChen.Endpoint.Mesh
end
end

-- CubatureSound.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Endpoint.Mesh
open Cubature

def costScale : ℝ := massScale * scale

theorem cost_pos : 0 < costScale := mul_pos mass_pos Spos

def Packed (path : List Plane) (n : ℕ) (q : ℤ) : Prop :=
  0 ≤ q ∧ ∃ μ : Measure Triple, μ ≤ volume.restrict (regionIn path) ∧
    μ univ = ENNReal.ofReal (n / massScale) ∧
    (∫⁻ p, orderedCharge p ∂μ) ≤ ENNReal.ofReal (q / costScale)

theorem packed_leaf {path : List Plane} {v : T} {k j : ℕ}
    (h : v.ok path k j = true) : Packed path v.det (v.det * v.score k j) := by
  obtain ⟨hn,hu⟩ := (cell_bound h).upper
  have hq : 0 ≤ v.score k j := by
    have := (le_div_iff₀ Spos).mp hn
    rw [zero_mul] at this
    exact_mod_cast this
  simp only [T.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨mul_nonneg (Int.natCast_nonneg _) hq, cellLaw v.real,
    cell_pack h.1.1.1.2 h.1.1.1.1 h.1.2,?_,?_⟩
  · rw [cell_eq,smul_apply,smul_eq_mul,
      Measure.map_apply (sampleCell_measurable _) MeasurableSet.univ,preimage_univ,
      measure_univ,mul_one]
  rw [cell_eq,lintegral_smul_measure,smul_eq_mul,Int.cast_mul,Int.cast_natCast,
    costScale,← div_mul_div_comm,ENNReal.ofReal_mul (div_nonneg (by positivity) mass_pos.le)]
  exact mul_le_mul_of_nonneg_left hu bot_le

theorem packed_branch {path : List Plane} {f : Plane} {n m : ℕ} {p q : ℤ}
    (left : Packed (f::path) n p) (right : Packed (f.neg::path) m q) :
    Packed path (n+m) (p+q) := by
  obtain ⟨hp,μ,hμ,mμ,cμ⟩ := left
  obtain ⟨hq,ν,hν,mν,cν⟩ := right
  have hd : Disjoint (regionIn (f::path)) (regionIn (f.neg::path)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hn : 0 < f.neg.real x := hy.1
    rw [Plane.neg_eq] at hn
    exact hx.1.not_ge (neg_pos.mp hn).le
  refine ⟨add_nonneg hp hq,μ+ν,?_,?_,?_⟩
  · refine (add_le_add hμ hν).trans ?_
    rw [← Measure.restrict_union hd (measurable_in (f.neg::path))]
    exact Measure.restrict_mono (union_subset inter_subset_right inter_subset_right) le_rfl
  · rw [add_apply,mμ,mν,Nat.cast_add,add_div,
      ENNReal.ofReal_add (div_nonneg (by positivity) mass_pos.le)
        (div_nonneg (by positivity) mass_pos.le)]
  rw [lintegral_add_measure,Int.cast_add,add_div,
    ENNReal.ofReal_add (div_nonneg (by exact_mod_cast hp) cost_pos.le)
      (div_nonneg (by exact_mod_cast hq) cost_pos.le)]
  exact add_le_add cμ cν

theorem packed {path : List Plane} {t : Tree} (h : t.valid path = true) :
    Packed path t.size t.charge := by
  induction t generalizing path with
  | leaf v k j => exact packed_leaf h
  | branch f a b iha ihb =>
    rw [Tree.valid,Bool.and_eq_true] at h
    exact packed_branch (iha h.1) (ihb h.2)

theorem certified {n : ℕ} {q : ℤ} (h : Chunk [] n q)
    (hs : n / massScale = (1:ℝ)/36) :
    high ≤ q / costScale := by
  obtain ⟨t,ht,rfl,rfl⟩ := h
  obtain ⟨hq,μ,hμ,hm,hc⟩ := packed ht
  have he : volume.restrict (regionIn []) = simplex3.restrict chamber := by
    rw [volume_eq,Measure.restrict_restrict measurable_chamber,regionIn]
  rw [he] at hμ
  have hu : μ univ = (simplex3.restrict chamber) univ := by
    rw [hm,hs,chamber_mass,ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 36)]
    norm_num
  let : IsFiniteMeasure μ := ⟨by rw [hm]; exact ENNReal.ofReal_lt_top⟩
  rw [Measure.eq_of_le_of_measure_univ_eq hμ hu,← high_sorted] at hc
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (by exact_mod_cast hq) cost_pos.le)).mp hc

end SpectralChen.Endpoint.Mesh
end
end
