import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.PencilSample

/-!
Unimodular spacing for direct Farey sampling of the reciprocal pencil.
The actual sample ordinates are σ(r/q+s/b)/2 and K/(qb)^(3/2)
for integer determinant-one frames. Both zero and nonzero relative upper-right
entries are counted, before the full horizontal large sieve. No spacing
hypothesis on the rounded (colour, depth) samples is needed.
-/

/- FramePack2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


section packing
variable {ι κ : Type*}

theorem pack_real {J : Finset ι} (w : ι → ℝ) {D : ℝ} (hD : 0≤D)
    (hd : ∀ i ∈ J,∀ j ∈ J, |w i-w j| ≤ D)
    (hs : ∀ i ∈ J,∀ j ∈ J, i≠j → 1≤|w i-w j|) :
    (J.card:ℝ) ≤ D+1 := by
  by_cases h : J.Nonempty
  · obtain ⟨m,hm,hmin⟩ := exists_min_image J w h
    let F := fun i => ⌊w i - w m⌋₊
    have hlo (i : ι) (hi : i ∈ J) : (F i:ℝ) ≤ w i - w m :=
      Nat.floor_le (sub_nonneg.mpr (hmin i hi))
    have hhi (i : ι) : w i - w m < F i + 1 := Nat.lt_floor_add_one _
    have hc : J.card ≤ (range (⌊D⌋₊+1)).card := by
      apply card_le_card_of_injOn F
      · intro i hi
        exact mem_range.mpr (Nat.lt_succ_of_le
          (Nat.floor_mono ((le_abs_self _).trans (hd i hi m hm))))
      · intro i hi j hj he
        by_contra hne
        have ha := hs i hi j hj hne
        have h1 := hlo i hi
        have h2 := hhi i
        rw [he] at h1 h2
        exact (not_lt.mpr ha) (abs_lt.mpr ⟨by linarith [hhi j],by linarith [hlo j hj]⟩)
    rw [card_range] at hc
    refine le_trans (b:=(⌊D⌋₊:ℝ)+1) ?_ (by gcongr;exact Nat.floor_le hD)
    exact_mod_cast hc
  · simp [not_nonempty_iff_eq_empty.mp h];linarith

theorem pack_fibers [DecidableEq κ] {J : Finset ι} (g : ι → κ) {B K : ℝ}
    (hB : 0≤B) (hn : ((J.image g).card:ℝ)≤K)
    (hs : ∀ V : Finset ι,V ⊆ J → ∀ k ∈ J.image g,(∀ i ∈ V,g i=k) → (V.card:ℝ)≤B) :
    (J.card:ℝ) ≤ K*B := by
  have he : (J.card:ℝ) =
      ∑ k ∈ J.image g,((J.filter fun i => g i=k).card:ℝ) := by
    simpa [nsmul_eq_mul] using (sum_fiberwise_of_maps_to
      (s:=J) (t:=J.image g) (g:=g) (fun i hi => mem_image_of_mem g hi)
      (fun _ => (1:ℝ))).symm
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn hB)
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun k hk => hs _ (filter_subset _ _) k hk fun _ hi => (mem_filter.mp hi).2

theorem pack_int {J : Finset ℤ} {D : ℝ} (hD : 0≤D)
    (hd : ∀ i ∈ J, |(i:ℝ)| ≤ D) :
    (J.card:ℝ) ≤ 2*D+1 := by
  refine pack_real (J:=J) (D:=2*D) (fun i : ℤ => (i:ℝ)) (by positivity) ?_ ?_
  · intro i hi j hj
    exact (abs_sub _ _).trans (by linarith [hd i hi,hd j hj])
  · intro i _ j _ hne
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)

theorem pack_int_image {J : Finset ι} (g : ι → ℤ) {D : ℝ} (hD : 0≤D)
    (hd : ∀ i ∈ J, |(g i:ℝ)| ≤ D) :
    ((J.image g).card:ℝ) ≤ 2*D+1 := by
  apply pack_int hD
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact hd _ hj

theorem pack_pairs [DecidableEq ι] [DecidableEq κ] (J : Finset ι) {T : Finset κ}
    (ξ : ι → κ) (hξ : ∀ i ∈ J,ξ i ∈ T) :
    repeats J T ξ = (((J ×ˢ J).filter (fun p => ξ p.1=ξ p.2)).card : ℝ) := by
  let S := (J ×ˢ J).filter (fun p => ξ p.1=ξ p.2)
  have he (k : κ) : (S.filter fun p => ξ p.1=k) =
      (J.filter fun i => ξ i=k) ×ˢ (J.filter fun i => ξ i=k) := by
    ext p
    simp only [S,mem_filter,mem_product]
    aesop
  unfold repeats
  have h : ∀ p ∈ S,ξ p.1 ∈ T := fun p hp => hξ _ (mem_product.mp (mem_filter.mp hp).1).1
  have hh := sum_fiberwise_of_maps_to (g:=fun p : ι × ι => ξ p.1) h (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,he,card_product,Nat.cast_mul] at hh
  simpa [S,layerCount2,sq] using hh

end packing

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FrameRel2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


/-- Unimodular coordinates for one Farey slope. The second column is signed. -/
structure Rider where
  q : ℤ
  b : ℤ
  r : ℤ
  s : ℤ
  deriving DecidableEq

theorem Rider.ext {X Y : Rider} (hq : X.q=Y.q) (hb : X.b=Y.b)
    (hr : X.r=Y.r) (hs : X.s=Y.s) : X=Y := by
  cases X
  cases Y
  simp only at hq hb hr hs
  subst_vars
  rfl

namespace Rider

def det (X : Rider) : ℤ := X.q*X.s-X.r*X.b

def rel (X Y : Rider) : Rider :=
  ⟨Y.q*X.s-Y.r*X.b,Y.b*X.s-Y.s*X.b,X.q*Y.r-X.r*Y.q,X.q*Y.s-X.r*Y.b⟩

def level (X : Rider) : ℝ := X.q*(X.b:ℝ)
def slope (X : Rider) : ℝ := X.b/(X.q:ℝ)
def position (R : ℝ) (X : Rider) : ℝ := 4*R^2*X.slope

structure Mark (D R : ℝ) (X : Rider) : Prop where
  unimod : X.det=1
  qlo : R ≤ X.q
  qhi : (X.q:ℝ) ≤ 2*R
  blo : D*R/32 ≤ X.b
  bhi : (X.b:ℝ) ≤ 32*D*R

variable {X Y : Rider} {D R : ℝ}

theorem rel_det (hx : X.det=1) (hy : Y.det=1) : (X.rel Y).det=1 := by
  rw [show (X.rel Y).det= X.det*Y.det by unfold rel det;dsimp;ring,hx,hy,one_mul]

theorem rel_top (hx : X.det=1) (Y : Rider) :
    (X.rel Y).q*X.q+(X.rel Y).r*X.b=Y.q := by
  simp only [rel]
  unfold det at hx
  linear_combination Y.q * hx

theorem rel_bot (hx : X.det=1) (Y : Rider) :
    (X.rel Y).b*X.q+(X.rel Y).s*X.b=Y.b := by
  simp only [rel]
  unfold det at hx
  linear_combination Y.b * hx

theorem rel_inv (hy : Y.det=1) (X : Rider) :
    (X.rel Y).s*Y.q-(X.rel Y).r*Y.b=X.q := by
  simp only [rel]
  unfold det at hy
  linear_combination X.q * hy

theorem equal_first (hx : X.det=1) (hy : Y.det=1) (hqx : 0<X.q) (hqy : 0<Y.q)
    (h : X.b*Y.q=Y.b*X.q) : X.q=Y.q ∧ X.b=Y.b := by
  have he : X.q=Y.q := by
    apply Int.dvd_antisymm hqx.le hqy.le
    · refine ⟨Y.q*X.s-Y.b*X.r,?_⟩
      unfold det at hx
      linear_combination -Y.q * hx - X.r * h
    · refine ⟨X.q*Y.s-X.b*Y.r,?_⟩
      unfold det at hy
      linear_combination -X.q * hy + Y.r * h
  exact ⟨he,mul_right_cancel₀ hqx.ne' (by rwa [←he] at h)⟩

theorem Mark.qpos (hx : Mark D R X) (hR : 0<R) : (0:ℝ)<X.q := hR.trans_le hx.qlo
theorem Mark.bpos (hx : Mark D R X) (hR : 0<R) (hD : 0<D) : (0:ℝ)<X.b :=
  lt_of_lt_of_le (by positivity) hx.blo

theorem Mark.sep (hx : Mark D R X) (hy : Mark D R Y) (hR : 0<R)
    (hne : ¬(X.q=Y.q ∧ X.b=Y.b)) :
    1 ≤ |position R X-position R Y| := by
  have hqx := hx.qpos hR
  have hqy := hy.qpos hR
  have he : X.b*Y.q-Y.b*X.q≠0 :=
    fun h => hne (equal_first hx.unimod hy.unimod (by exact_mod_cast hqx)
      (by exact_mod_cast hqy) (sub_eq_zero.mp h))
  have h1 : 1 ≤ |(X.b:ℝ)*Y.q-Y.b*X.q| := by exact_mod_cast Int.one_le_abs he
  rw [position,position,slope,slope,←mul_sub,div_sub_div _ _ hqx.ne' hqy.ne',
    abs_mul,abs_div,abs_of_pos (show 0<4*R^2 by positivity),
    abs_of_pos (mul_pos hqx hqy),←mul_div_assoc,le_div_iff₀ (mul_pos hqx hqy)]
  calc
    _ ≤ (2*R)*(2*R) := by rw [one_mul];gcongr;exact hx.qhi;exact hy.qhi
    _ = 4*R^2*1 := by ring
    _ ≤ _ := by gcongr; rwa [mul_comm (X.q:ℝ)]

theorem Mark.range (hx : Mark D R X) (hR : 0<R) (hD : 0<D) :
    0 ≤ position R X ∧ position R X ≤ 128*D*R^2 := by
  have hq := hx.qpos hR
  have hb := hx.bpos hR hD
  have h : X.slope ≤ 32*D := by
    rw [slope,div_le_iff₀ hq]
    exact hx.bhi.trans (by gcongr;exact hx.qlo)
  refine ⟨by unfold position slope;positivity,?_⟩
  exact (mul_le_mul_of_nonneg_left h (show 0≤4*R^2 by positivity)).trans (by ring_nf;exact le_rfl)

/-- Only first-column injectivity is required; an orientation can be handled separately. -/
structure Fleet (D R : ℝ) (J : Finset Rider) : Prop where
  hD : 1≤D
  hR : 1/2≤R
  mark : ∀ X ∈ J,Mark D R X
  inj : ∀ X ∈ J,∀ Y ∈ J,X.q=Y.q → X.b=Y.b → X=Y

variable {J : Finset Rider}

theorem Fleet.card (hj : Fleet D R J) : (J.card:ℝ) ≤ 132*D*R^2 := by
  have hD : 0<D := by linarith [hj.hD]
  have hR : 0<R := by linarith [hj.hR]
  have h : 1≤4*D*R^2 := by
    calc
      _ = 4*1*(1/2:ℝ)^2 := by norm_num
      _ ≤ _ := by gcongr;exact hj.hD;exact hj.hR
  refine (pack_real (J:=J) (position R) (D:=128*D*R^2) (by positivity) ?_ ?_).trans
    (by linarith)
  · intro i hi j hj'
    obtain ⟨hi1,hi2⟩ := (hj.mark i hi).range hR hD
    obtain ⟨hj1,hj2⟩ := (hj.mark j hj').range hR hD
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro i hi j hj' hne
    exact (hj.mark i hi).sep (hj.mark j hj') hR fun H => hne (hj.inj i hi j hj' H.1 H.2)

end Rider

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FrameDrift3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider
variable {X Y U V M : Rider} {R D T : ℝ}

/-- Exact integer difference law, after clearing denominators. -/
theorem drift_identity (hm : M.det=1) (hx : X.det=1) (hu : U.det=1)
    (he : X.rel Y=M) (he' : U.rel V=M) :
    (Y.q*Y.b-X.q*X.b)*U.q^2-(V.q*V.b-U.q*U.b)*X.q^2 =
      M.r*(X.b*U.q-U.b*X.q)*(Y.b*U.q+V.b*X.q) := by
  have h1 := rel_top hx Y
  have h2 := rel_bot hx Y
  have h3 := rel_top hu V
  have h4 := rel_bot hu V
  rw [he] at h1 h2
  rw [he'] at h3 h4
  rw [←h1,←h2,←h3,←h4]
  unfold det at hm
  linear_combination X.q*U.q*(X.b*U.q-U.b*X.q)*hm

theorem drift_col (hx : Mark D R X) (hy : Mark D R Y)
    (hd : |Y.level-X.level| ≤ D*T) (hD : 0<D) (hR : 0<R) (hT : 0≤T)
    (hu : Mark D R U) (hv : Mark D R V)
    (hd' : |V.level-U.level| ≤ D*T) (he : X.rel Y=M) (he' : U.rel V=M) :
    |(M.r:ℝ)| * |(X.b:ℝ)*U.q-U.b*X.q| ≤ 128*T := by
  have hm := rel_det hx.unimod hy.unimod
  rw [he] at hm
  have hid : (Y.level-X.level)*(U.q:ℝ)^2-(V.level-U.level)*(X.q:ℝ)^2 =
      (M.r:ℝ)*((X.b:ℝ)*U.q-U.b*(X.q:ℝ))*((Y.b:ℝ)*U.q+V.b*(X.q:ℝ)) := by
    unfold level
    exact_mod_cast drift_identity hm hx.unimod hu.unimod he he'
  have hqx := hx.qpos hR
  have hqu := hu.qpos hR
  have hby := hy.bpos hR hD
  have hbv := hv.bpos hR hD
  have hmin : D*R^2/16 ≤ (Y.b:ℝ)*U.q+V.b*X.q := by
    calc
      _ = (D*R/32)*R+(D*R/32)*R := by ring
      _ ≤ _ := by gcongr;exact hy.blo;exact hu.qlo;exact hv.blo;exact hx.qlo
  apply le_of_mul_le_mul_right _ (show 0 < D*R^2/16 by positivity)
  calc
    _ ≤ |(M.r:ℝ)| * |(X.b:ℝ)*U.q-U.b*X.q| * ((Y.b:ℝ)*U.q+V.b*(X.q:ℝ)) := by
      exact mul_le_mul_of_nonneg_left hmin (by positivity)
    _ = |(Y.level-X.level)*(U.q:ℝ)^2-(V.level-U.level)*(X.q:ℝ)^2| := by
      rw [hid,abs_mul,abs_mul,abs_of_pos (show 0<(Y.b:ℝ)*U.q+V.b*X.q by positivity)]
    _ ≤ |(Y.level-X.level)*(U.q:ℝ)^2|+|(V.level-U.level)*(X.q:ℝ)^2| := abs_sub _ _
    _ ≤ D*T*(2*R)^2+D*T*(2*R)^2 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (U.q:ℝ)),abs_of_nonneg (sq_nonneg (X.q:ℝ))]
      gcongr;exact hu.qhi;exact hx.qhi
    _ = _ := by ring

theorem drift_spread (hx : Mark D R X) (hy : Mark D R Y)
    (hd : |Y.level-X.level| ≤ D*T) (hD : 0<D) (hR : 0<R) (hT : 0≤T)
    (hu : Mark D R U) (hv : Mark D R V)
    (hd' : |V.level-U.level| ≤ D*T) (he : X.rel Y=M) (he' : U.rel V=M) (hr : M.r≠0) :
    |position R X-position R U| ≤ 512*T/|(M.r:ℝ)| := by
  have hm := drift_col hx hy hd hD hR hT hu hv hd' he he'
  have hqx := hx.qpos hR
  have hqu := hu.qpos hR
  have hm0 : 0 < |(M.r:ℝ)| := abs_pos.mpr (by exact_mod_cast hr)
  have huq : R^2 ≤ (X.q:ℝ)*U.q := by rw [sq];gcongr;exact hx.qlo;exact hu.qlo
  rw [position,position,slope,slope,←mul_sub,div_sub_div _ _ hqx.ne' hqu.ne',
    abs_mul,abs_div,abs_of_pos (show 0<4*R^2 by positivity),
    abs_of_pos (mul_pos hqx hqu),←mul_div_assoc,
    div_le_div_iff₀ (mul_pos hqx hqu) hm0,mul_comm (X.q:ℝ) (U.b:ℝ)]
  calc
    _ = 4*R^2*(|(M.r:ℝ)| * |(X.b:ℝ)*U.q-U.b*X.q|) := by ring
    _ ≤ 4*R^2*(128*T) := by gcongr
    _ = 512*T*R^2 := by ring
    _ ≤ _ := by gcongr

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FrameBands -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider
variable {X Y U V M P : Rider} {R D T : ℝ}

theorem off_bound (hx : Mark D R X) (hy : Mark D R Y)
    (hD : 1≤D) (hR : 0<R) (he : X.rel Y=M) (hr : M.r≠0) :
    |(M.q:ℝ)| ≤ 34*D* |(M.r:ℝ)| ∧ |(M.s:ℝ)| ≤ 34*D* |(M.r:ℝ)| := by
  have hD' : 0<D := by linarith
  have hq := hx.qpos hR
  have hq' := hy.qpos hR
  have hb := hx.bpos hR hD'
  have hb' := hy.bpos hR hD'
  have h1 : 1 ≤ |(M.r:ℝ)| := by exact_mod_cast Int.one_le_abs hr
  have h2 : 1 ≤ D* |(M.r:ℝ)| := one_le_mul_of_one_le_of_one_le hD h1
  have h3 : (M.q:ℝ)*X.q=Y.q-(M.r:ℝ)*X.b := by
    have h := rel_top hx.unimod Y
    rw [he] at h
    exact_mod_cast eq_sub_of_add_eq h
  have h4 : (M.s:ℝ)*Y.q=X.q+(M.r:ℝ)*Y.b := by
    have h := rel_inv hy.unimod X
    rw [he] at h
    exact_mod_cast eq_add_of_sub_eq h
  have hl : 2*R+|(M.r:ℝ)| * (32*D*R) ≤ 34*D* |(M.r:ℝ)| * R := by
    linarith [mul_le_mul_of_nonneg_left h2 hR.le]
  constructor
  · apply le_of_mul_le_mul_right _ hR
    calc
      _ ≤ |(M.q:ℝ)| * (X.q:ℝ) := by gcongr;exact hx.qlo
      _ = |Y.q-(M.r:ℝ)*X.b| := by rw [←h3,abs_mul,abs_of_pos hq]
      _ ≤ |(Y.q:ℝ)|+|(M.r:ℝ)*X.b| := abs_sub _ _
      _ ≤ 2*R+|(M.r:ℝ)| * (32*D*R) := by
        rw [abs_of_pos hq',abs_mul,abs_of_pos hb];gcongr;exact hy.qhi;exact hx.bhi
      _ ≤ _ := hl
  · apply le_of_mul_le_mul_right _ hR
    calc
      _ ≤ |(M.s:ℝ)| * (Y.q:ℝ) := by gcongr;exact hy.qlo
      _ = |X.q+(M.r:ℝ)*Y.b| := by rw [←h4,abs_mul,abs_of_pos hq']
      _ ≤ |(X.q:ℝ)|+|(M.r:ℝ)*Y.b| := abs_add_le _ _
      _ ≤ 2*R+|(M.r:ℝ)| * (32*D*R) := by
        rw [abs_of_pos hq,abs_mul,abs_of_pos hb'];gcongr;exact hx.qhi;exact hy.bhi
      _ ≤ _ := hl

theorem off_congruence (hm : M.det=1) (hp : P.det=1) (hq : M.q=P.q)
    (hr : M.r=P.r) : M.r ∣ M.s-P.s := by
  refine ⟨M.b*P.s-P.b*M.s,?_⟩
  unfold det at hm hp
  rw [←hq,←hr] at hp
  linear_combination P.s*hm-M.s*hp

theorem off_unique (hm : M.det=1) (hp : P.det=1) (hq : M.q=P.q)
    (hr : M.r=P.r) (h : M.r≠0) (hs : M.s=P.s) : M=P := by
  unfold det at hm hp
  rw [←hq,←hr,←hs] at hp
  have hb : M.b=P.b := mul_left_cancel₀ h (by linarith)
  exact Rider.ext hq hb hr hs

theorem on_bound (hx : Mark D R X) (hy : Mark D R Y)
    (hR : 0<R) (he : X.rel Y=M) (hr : M.r=0) (hd : |Y.level-X.level| ≤ D*T) :
    M.q=1 ∧ M.s=1 ∧ |(M.b:ℝ)| ≤ D*T/R^2 := by
  have hq := hx.qpos hR
  have hq' := hy.qpos hR
  have hqi : 0<X.q := by exact_mod_cast hq
  have hqi' : 0<Y.q := by exact_mod_cast hq'
  have h1 := rel_det hx.unimod hy.unimod
  have h2 := rel_top hx.unimod Y
  have h3 := rel_bot hx.unimod Y
  rw [he,det,hr,zero_mul,sub_zero] at h1
  rw [he,hr,zero_mul,add_zero] at h2
  rw [he] at h3
  have ha : M.q=1 := Int.eq_one_of_mul_eq_one_right
    (by by_contra! h;exact (mul_nonpos_of_nonpos_of_nonneg h.le hqi.le).not_gt (h2.symm ▸ hqi')) h1
  rw [ha,one_mul] at h1 h2
  rw [h1,one_mul] at h3
  have h4 : Y.level-X.level=(M.b:ℝ)*X.q^2 := by
    unfold level
    rw [←h2,←h3];push_cast;ring
  rw [h4,abs_mul,abs_of_nonneg (sq_nonneg (X.q:ℝ))] at hd
  refine ⟨ha,h1,(le_div_iff₀ (by positivity)).mpr (le_trans ?_ hd)⟩
  gcongr;exact hx.qlo

end Rider

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FrameSlice -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider

abbrev Duo := Rider × Rider
def motion (p : Duo) := p.1.rel p.2

/-- A pair with small relative determinant entry and nearby hyperbolic levels. -/
structure Nearby (J : Finset Rider) (D T : ℝ) (p : Duo) : Prop where
  fst : p.1 ∈ J
  snd : p.2 ∈ J
  dr : |p.2.level-p.1.level| ≤ D*T
  side : |((motion p).r:ℝ)| ≤ T

variable {J : Finset Rider} {W : Finset Duo} {p p' : Duo} {D R T : ℝ}

theorem Fleet.unimod (hj : Fleet D R J) (h : Nearby J D T p) : (motion p).det=1 :=
  rel_det (hj.mark _ h.fst).unimod (hj.mark _ h.snd).unimod

theorem Fleet.unique (hj : Fleet D R J) (h : Nearby J D T p) (h' : Nearby J D T p')
    (hm : motion p=motion p') (h1 : p.1=p'.1) : p=p' := by
  have hx := (hj.mark p.1 h.fst).unimod
  have hx' := (hj.mark p'.1 h'.fst).unimod
  have ha := rel_top hx p.2
  have hb := rel_bot hx p.2
  unfold motion at hm
  rw [hm,h1] at ha hb
  exact Prod.ext h1 (hj.inj _ h.snd _ h'.snd
    (ha.symm.trans (rel_top hx' _)) (hb.symm.trans (rel_bot hx' _)))

theorem Fleet.on (hj : Fleet D R J) (hT : 0≤T)
    (hw : ∀ p ∈ W, Nearby J D T p) (h0 : ∀ p ∈ W,(motion p).r=0) :
    (W.card:ℝ) ≤ 132*D*R^2 + 264*D^2*T := by
  have hD : 0<D := by linarith [hj.hD]
  have hR : 0<R := by linarith [hj.hR]
  have hs : ((W.image Prod.fst).card:ℝ) ≤ 132*D*R^2 := by
    refine le_trans ?_ hj.card
    exact_mod_cast card_le_card (show W.image Prod.fst ⊆ J by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact (hw p hp).fst)
  have hd (p : Duo) (hp : p ∈ W) :
      (motion p).q=1 ∧ (motion p).s=1 ∧ |((motion p).b:ℝ)| ≤ D*T/R^2 :=
    on_bound (hj.mark _ (hw p hp).fst) (hj.mark _ (hw p hp).snd)
      hR rfl (h0 p hp) (hw p hp).dr
  rw [show 132*D*R^2 + 264*D^2*T=132*D*R^2*(2*(D*T/R^2)+1) by field_simp;ring]
  refine pack_fibers Prod.fst (by positivity) hs ?_
  intro V hv X _ hx
  let g := fun p => (motion p).b
  have hi : Set.InjOn g V := by
    intro p hp p' hp' he
    have h1 := hd p (hv hp)
    have h2 := hd p' (hv hp')
    exact hj.unique (hw p (hv hp)) (hw p' (hv hp'))
      (Rider.ext (h1.1.trans h2.1.symm) he ((h0 p (hv hp)).trans (h0 p' (hv hp')).symm)
        (h1.2.1.trans h2.2.1.symm)) ((hx p hp).trans (hx p' hp').symm)
  rw [← card_image_of_injOn hi]
  exact pack_int_image g (by positivity) fun p hp => (hd p (hv hp)).2.2

theorem Fleet.matrix_slice (hj : Fleet D R J) (hT : 0≤T)
    (hw : ∀ p ∈ W, Nearby J D T p) {M : Rider}
    (hf : ∀ p ∈ W,motion p=M) (hr : M.r≠0) (hb : |(M.r:ℝ)| ≤ T) :
    (W.card:ℝ) ≤ 513*T/|(M.r:ℝ)| := by
  have hD : 0<D := by linarith [hj.hD]
  have hR : 0<R := by linarith [hj.hR]
  have hmr : 0 < |(M.r:ℝ)| := abs_pos.mpr (by exact_mod_cast hr)
  refine le_trans (pack_real (J:=W) (fun p => position R p.1) (D:=512*T/|(M.r:ℝ)|)
    (by positivity) ?_ ?_) ?_
  · intro p hp p' hp'
    have ha := hw p hp
    have hb' := hw p' hp'
    exact drift_spread (hj.mark _ ha.fst) (hj.mark _ ha.snd) ha.dr hD hR hT
      (hj.mark _ hb'.fst) (hj.mark _ hb'.snd) hb'.dr (hf p hp) (hf p' hp') hr
  · intro p hp p' hp' hne
    have ha := hw p hp
    have hb' := hw p' hp'
    exact (hj.mark _ ha.fst).sep (hj.mark _ hb'.fst) hR fun h =>
      hne (hj.unique ha hb' ((hf p hp).trans (hf p' hp').symm)
        (hj.inj _ ha.fst _ hb'.fst h.1 h.2))
  · rw [div_add_one hmr.ne',div_le_div_iff_of_pos_right hmr];linarith

theorem Fleet.corner_slice (hj : Fleet D R J) (hT : 0≤T)
    (hw : ∀ p ∈ W, Nearby J D T p) {a v : ℤ}
    (ha : ∀ p ∈ W,(motion p).q=a) (hv : ∀ p ∈ W,(motion p).r=v)
    (hne : v≠0) (hb : |(v:ℝ)| ≤ T) :
    (W.card:ℝ) ≤ 69*D*(513*T/|(v:ℝ)|) := by
  have hD : 0<D := by linarith [hj.hD]
  have hR : 0<R := by linarith [hj.hR]
  have hu : 0 < |(v:ℝ)| := abs_pos.mpr (by exact_mod_cast hne)
  have hc (M : Rider) (hm : M ∈ W.image motion) :
      M.det=1 ∧ M.q=a ∧ M.r=v ∧ |(M.s:ℝ)| ≤ 34*D* |(v:ℝ)| := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    have h := hw p hp
    refine ⟨hj.unimod h,ha p hp,hv p hp,?_⟩
    rw [←hv p hp]
    exact (off_bound (hj.mark _ h.fst) (hj.mark _ h.snd) hj.hD hR
      (M:=motion p) rfl (by rwa [hv p hp])).2
  have hcount : ((W.image motion).card:ℝ) ≤ 69*D := by
    refine le_trans (pack_real (J:=W.image motion) (fun M => M.s/|(v:ℝ)|)
      (D:=68*D) (by positivity) ?_ ?_) (by linarith [hj.hD])
    · intro M hm P hp
      rw [←sub_div,abs_div,abs_abs,div_le_iff₀ hu]
      exact (abs_sub _ _).trans (by linarith [(hc M hm).2.2.2,(hc P hp).2.2.2])
    · intro M hm P hp hne'
      obtain ⟨h1,h2,h3,_⟩ := hc M hm
      obtain ⟨h4,h5,h6,_⟩ := hc P hp
      have hne'' : M.s≠P.s := fun he => hne' (off_unique h1 h4 (h2.trans h5.symm)
        (h3.trans h6.symm) (by rwa [h3]) he)
      have hd := off_congruence h1 h4 (h2.trans h5.symm) (h3.trans h6.symm)
      rw [h3] at hd
      obtain ⟨k,hk⟩ := hd
      have hk0 : k≠0 := by intro hz;rw [hz,mul_zero] at hk;exact hne'' (sub_eq_zero.mp hk)
      rw [←sub_div,abs_div,abs_abs,le_div_iff₀ hu,one_mul]
      have hi : |v| ≤ |M.s-P.s| := by
        rw [hk,abs_mul];exact le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hk0)
      exact_mod_cast hi
  refine pack_fibers motion (by positivity) hcount ?_
  intro V hV M hm hM
  have he := (hc M hm).2.2.1
  rw [←he]
  exact hj.matrix_slice hT (fun p hp => hw p (hV hp)) hM (by rwa [he]) (by rwa [he])

end Rider

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FrameCount -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider
variable {J : Finset Rider} {W : Finset Duo} {D R T : ℝ}

theorem Fleet.side_slice (hj : Fleet D R J) (hT : 0≤T)
    (hw : ∀ p ∈ W, Nearby J D T p) {v : ℤ} (hv : ∀ p ∈ W,(motion p).r=v)
    (hne : v≠0) (hb : |(v:ℝ)| ≤ T) :
    (W.card:ℝ) ≤ 2500000*D^2*T := by
  have hD : 0<D := by linarith [hj.hD]
  have hR : 0<R := by linarith [hj.hR]
  have hu : 1 ≤ |(v:ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hv0 : 0 < |(v:ℝ)| := by linarith
  let g := fun p => (motion p).q
  have hc : ((W.image g).card:ℝ) ≤ 69*D* |(v:ℝ)| := by
    refine le_trans (pack_int_image (J:=W) g (D:=34*D* |(v:ℝ)|) (by positivity) ?_)
      (by linarith [one_le_mul_of_one_le_of_one_le hj.hD hu])
    intro p hp
    have h := hw p hp
    rw [←hv p hp]
    exact (off_bound (hj.mark _ h.fst) (hj.mark _ h.snd) hj.hD hR
      (M:=motion p) rfl (by rwa [hv p hp])).1
  calc
    _ ≤ 69*D* |(v:ℝ)| * (69*D*(513*T/|(v:ℝ)|)) := by
      refine pack_fibers g (by positivity) hc ?_
      intro V hV a _ ha
      exact hj.corner_slice hT (fun p hp => hw p (hV hp)) ha
        (fun p hp => hv p (hV hp)) hne hb
    _ = 2442393*D^2*T := by field_simp;ring
    _ ≤ _ := by gcongr;norm_num

theorem Fleet.off (hj : Fleet D R J) (hT : 0≤T)
    (hw : ∀ p ∈ W, Nearby J D T p) (h0 : ∀ p ∈ W,(motion p).r≠0) :
    (W.card:ℝ) ≤ 7500000*D^2*T^2 := by
  let g := fun p => (motion p).r
  by_cases h : W.Nonempty
  · obtain ⟨p,hp⟩ := h
    have h1 : 1≤T := le_trans (by exact_mod_cast Int.one_le_abs (h0 p hp)) (hw p hp).side
    have hcard : ((W.image g).card:ℝ) ≤ 3*T :=
      (pack_int_image g hT fun p hp => (hw p hp).side).trans (by linarith)
    rw [show 7500000*D^2*T^2=3*T*(2500000*D^2*T) by ring]
    refine pack_fibers g (by positivity) hcard ?_
    intro V hV v hv hEq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact hj.side_slice hT (fun i hi => hw i (hV hi)) hEq (h0 i hi) (hw i hi).side
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero];positivity

theorem Fleet.pairs (hj : Fleet D R J) (hT : 0≤T) (hw : ∀ p ∈ W, Nearby J D T p) :
    (W.card:ℝ) ≤ 132*D*R^2 + 264*D^2*T + 7500000*D^2*T^2 := by
  let f := fun p => (motion p).r=0
  have hcard : (W.card:ℝ) = ((W.filter f).card:ℝ) + ((W.filter (fun p => ¬f p)).card:ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=W) f).symm
  rw [hcard]
  exact add_le_add
    (hj.on hT (fun p hp => hw _ (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2))
    (hj.off hT (fun p hp => hw _ (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2))

theorem Fleet.repeat_bound {κ : Type*} [DecidableEq κ] {S : Finset κ}
    (hj : Fleet D R J) (hT : 0≤T)
    (ξ : Rider → κ) (hξ : ∀ X ∈ J,ξ X ∈ S)
    (hd : ∀ X ∈ J,∀ Y ∈ J,ξ X=ξ Y → |Y.level-X.level| ≤ D*T ∧ |((X.rel Y).r:ℝ)| ≤ T) :
    repeats J S ξ ≤ 132*D*R^2 + 264*D^2*T + 7500000*D^2*T^2 := by
  rw [pack_pairs J ξ hξ]
  apply hj.pairs hT
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  exact ⟨ha,hb,(hd _ ha _ hb he).1,(hd _ ha _ hb he).2⟩

theorem Fleet.repeat_normalized {κ : Type*} [DecidableEq κ] {S : Finset κ}
    (hj : Fleet D R J) (hT : 0≤T) {A : ℝ} (ha : 1≤A) (ht : D*T ≤ A*R^2)
    (ht' : D*T^2 ≤ A^2*R^2)
    (ξ : Rider → κ) (hξ : ∀ X ∈ J,ξ X ∈ S)
    (hd : ∀ X ∈ J,∀ Y ∈ J,ξ X=ξ Y → |Y.level-X.level| ≤ D*T ∧ |((X.rel Y).r:ℝ)| ≤ T) :
    repeats J S ξ ≤ 8000000*A^2*D*R^2 := by
  have hD : 0<D := by linarith [hj.hD]
  have ha' : 1≤A^2 := one_le_pow₀ ha
  have ha'' := ht.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ ha (by decide : 2≠(0:ℕ)))
    (sq_nonneg R))
  refine (hj.repeat_bound hT ξ hξ hd).trans ?_
  linarith [mul_le_mul_of_nonneg_left ht' hD.le,
    mul_le_mul_of_nonneg_left ha'' hD.le,
    mul_le_mul_of_nonneg_right ha' (show 0≤D*R^2 by positivity),
    show 0≤A^2*D*R^2 by positivity]

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FrameTag2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider
variable {X Y : Rider} {D R F K : ℝ} {C Z : ℕ} {σ : ℤ}

def tag (C : ℕ) (x : ℝ) := min C (⌊x⌋₊+1)

theorem tag_close (hc : 1 ≤ C) {x : ℝ} (hx : 0≤x) (hu : x≤C) :
    tag C x ∈ Icc 1 C ∧ x ≤ tag C x ∧ (tag C x:ℝ) ≤ x+1 := by
  refine ⟨mem_Icc.mpr ⟨le_min hc (by omega),min_le_left _ _⟩,?_⟩
  simp only [tag,Nat.cast_min,Nat.cast_add,Nat.cast_one]
  exact ⟨le_min hu (Nat.lt_floor_add_one _).le,
    min_le_of_right_le (add_le_add_left (Nat.floor_le hx) _)⟩

def lean (σ : ℤ) (X : Rider) : ℝ :=
  σ*((X.r/(X.q:ℝ)+X.s/(X.b:ℝ))/2)
def depth (K : ℝ) (X : Rider) : ℝ :=
  K/(Real.sqrt X.level)^3
def hue (C : ℕ) (σ : ℤ) (X : Rider) : ℕ := tag C (C*X.lean σ)
def band (Z : ℕ) (K : ℝ) (X : Rider) : ℕ := tag Z (X.depth K)

theorem Mark.level_box (hx : Mark D R X) (hR : 0<R) (hD : 0<D) :
    D*R^2/32 ≤ X.level ∧ X.level ≤ 64*D*R^2 := by
  have hqx := hx.qpos hR
  have hbx := hx.bpos hR hD
  unfold level
  rw [show D*R^2/32=R*(D*R/32) by ring,show 64*D*R^2=2*R*(32*D*R) by ring]
  exact ⟨mul_le_mul hx.qlo hx.blo (by positivity) hqx.le,
    mul_le_mul hx.qhi hx.bhi hbx.le (by positivity)⟩

theorem Mark.lean_diff (hx : Mark D R X) (hR : 0<R) (hD : 0<D) :
    X.lean σ - σ*(X.r/(X.q:ℝ)) = σ/(2*X.level) := by
  have hqx := hx.qpos hR
  have hbx := hx.bpos hR hD
  have hd : (X.q:ℝ)*X.s-X.r*X.b=1 := by
    exact_mod_cast (show X.q*X.s-X.r*X.b=1 from hx.unimod)
  unfold lean level
  field_simp
  linear_combination (σ:ℝ)*hd

theorem hue_ok (hc : 1≤C) (hx : 0 ≤ X.lean σ) (hu : X.lean σ ≤ 1) :
    hue C σ X ∈ Icc 1 C ∧ X.lean σ ≤ grid C (hue C σ X) ∧
      |grid C (hue C σ X)-X.lean σ| ≤ 1/(C:ℝ) := by
  have hc0 : (0:ℝ)<C := by positivity
  have h := tag_close hc (show 0≤(C:ℝ)*X.lean σ by positivity)
    (mul_le_of_le_one_right hc0.le hu)
  have h1 : X.lean σ ≤ grid C (hue C σ X) := by
    unfold grid hue
    rw [le_div_iff₀ hc0,mul_comm]
    exact h.2.1
  refine ⟨h.1,h1,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  unfold grid hue
  rw [div_sub' hc0.ne',div_le_div_iff_of_pos_right hc0]
  linarith [h.2.2]

theorem band_ok (hz : 1≤Z) (hx : 0 ≤ X.depth K) (hu : X.depth K ≤ Z) :
    band Z K X ∈ Icc 1 Z ∧ X.depth K ≤ band Z K X ∧ (band Z K X:ℝ) ≤ X.depth K+1 :=
  tag_close hz hx hu

theorem depth_antitone {X Y : Rider} (hK : 0≤K) (hx : 0<X.level) (h : X.level≤Y.level) :
    Y.depth K * Y.level ≤ X.depth K * X.level := by
  have hy : 0<Y.level := hx.trans_le h
  have hd (Z : Rider) (hz : 0<Z.level) : Z.depth K * Z.level=K/Real.sqrt Z.level := by
    have hz' := Real.sqrt_pos_of_pos hz
    unfold depth
    field_simp
    rw [Real.sq_sqrt hz.le]
  rw [hd X hx,hd Y hy]
  gcongr

theorem depth_spacing_one (hK : 0≤K) (hx : 0<X.level) (h : X.level ≤ Y.level)
    (hm : F ≤ Y.depth K) (hd : X.depth K ≤ Y.depth K+1) :
    (Y.level-X.level)*F ≤ X.level := by
  have hu := depth_antitone hK hx h
  have hl := mul_le_mul_of_nonneg_right hd hx.le
  exact (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h)).trans (by linarith)

theorem Mark.depth_spacing (hx : Mark D R X) (hy : Mark D R Y)
    (hD : 0<D) (hR : 0<R) (hK : 0≤K) (hF : 0<F) (hz : 1≤Z)
    (hx1 : F≤X.depth K) (hx2 : X.depth K≤Z) (hy1 : F≤Y.depth K) (hy2 : Y.depth K≤Z)
    (he : band Z K X=band Z K Y) :
    |Y.level-X.level| ≤ D*(136*R^2/F) := by
  obtain ⟨x1,x2⟩ := hx.level_box hR hD
  obtain ⟨y1,y2⟩ := hy.level_box hR hD
  have hx0 : 0<X.level := lt_of_lt_of_le (by positivity) x1
  have hy0 : 0<Y.level := lt_of_lt_of_le (by positivity) y1
  obtain ⟨_,h1,h2⟩ := band_ok hz (hF.le.trans hx1) hx2
  obtain ⟨_,h3,h4⟩ := band_ok hz (hF.le.trans hy1) hy2
  rw [he] at h1 h2
  rw [←mul_div_assoc,le_div_iff₀ hF]
  rcases le_total X.level Y.level with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [depth_spacing_one hK hx0 h hy1 (h1.trans h4)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [depth_spacing_one hK hy0 h hx1 (h3.trans h2)]

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FrameFocus2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider
variable {X Y : Rider} {J : Finset Rider} {D R F K : ℝ} {C Z : ℕ} {σ : ℤ}

theorem Mark.hue_spacing (hx : Mark D R X) (hy : Mark D R Y)
    (hD : 0<D) (hR : 0<R) (hs : |σ|=1) (hF : 0<F)
    (hf : F≤D*R^2) (hc : 1≤C) (hfc : F≤C)
    (hx1 : 0≤X.lean σ) (hx2 : X.lean σ≤1) (hy1 : 0≤Y.lean σ) (hy2 : Y.lean σ≤1)
    (he : hue C σ X=hue C σ Y) :
    |((X.rel Y).r:ℝ)| ≤ 136*R^2/F := by
  have hσ : |(σ:ℝ)|=1 := by exact_mod_cast hs
  have hqx := hx.qpos hR
  have hqy := hy.qpos hR
  have hi (P : Rider) (hp : Mark D R P) (hp1 : 0≤P.lean σ) (hp2 : P.lean σ≤1) :
      |grid C (hue C σ P)-σ*(P.r/(P.q:ℝ))| ≤ 17/F := by
    have hl := hf.trans (show D*R^2≤32*P.level by linarith [(hp.level_box hR hD).1])
    have hp0 : 0<P.level := by linarith
    have h1 := (hue_ok hc hp1 hp2).2.2
    have h2 : |P.lean σ - σ*(P.r/(P.q:ℝ))| ≤ 16/F := by
      rw [hp.lean_diff hR hD,abs_div,hσ,abs_of_pos (by positivity : 0<2*P.level),
        div_le_div_iff₀ (by positivity) hF]
      linarith
    refine le_trans (abs_sub_le _ (P.lean σ) _) ?_
    exact (add_le_add (h1.trans (one_div_le_one_div_of_le hF hfc)) h2).trans (by rw [←add_div];norm_num)
  have hiX := hi X hx hx1 hx2
  have hiY := hi Y hy hy1 hy2
  rw [he] at hiX
  have h3 : |(σ:ℝ)*(Y.r/(Y.q:ℝ)) - σ*(X.r/(X.q:ℝ))| ≤ 34/F := by
    rw [abs_sub_comm] at hiY
    exact (abs_sub_le _ (grid C (hue C σ Y)) _).trans ((add_le_add hiY hiX).trans (by rw [←add_div];norm_num))
  rw [←mul_sub,abs_mul,hσ,one_mul,div_sub_div _ _ hqy.ne' hqx.ne',
    abs_div,abs_of_pos (by positivity : 0<(Y.q:ℝ)*X.q),
    div_le_iff₀ (by positivity)] at h3
  have h4 : ((X.rel Y).r:ℝ)=(Y.r:ℝ)*X.q-Y.q*X.r := by simp [rel,mul_comm]
  rw [h4]
  calc
    _ ≤ 34/F * (Y.q*X.q:ℝ) := h3
    _ ≤ 34/F * (2*R*(2*R)) := by gcongr;exact hy.qhi;exact hx.qhi
    _ = _ := by ring

/-- Resolution of the two true sample coordinates. -/
structure Focus (J : Finset Rider) (σ : ℤ) (D R K F : ℝ) (C Z : ℕ)  : Prop extends Fleet D R J where
  sign : |σ|=1
  depth0 : 0≤K
  dmin : ∀ X ∈ J,F ≤ X.depth K
  dmax : ∀ X ∈ J,X.depth K ≤ Z
  cbox : ∀ X ∈ J,0 ≤ X.lean σ ∧ X.lean σ ≤ 1
  high : D*R^2 ≤ F^2
  low : F ≤ D*R^2
  wide : D ≤ F
  hfc : F ≤ C
  hc : 1≤C
  hz : 1≤Z

theorem Focus.grid (h : Focus J σ D R K F C Z) (X : Rider) (hx : X ∈ J) :
    rowFrequency (hue C σ) (band Z K) X ∈ sampleGrid C Z := by
  have hF : 0<F := by linarith [h.wide,h.hD]
  have hc := h.cbox X hx
  exact mem_product.mpr ⟨(hue_ok h.hc hc.1 hc.2).1,
    (band_ok h.hz (hF.le.trans (h.dmin X hx)) (h.dmax X hx)).1⟩

theorem Focus.packing (h : Focus J σ D R K F C Z) :
    repeats J (sampleGrid C Z) (rowFrequency (hue C σ) (band Z K)) ≤
      147968000000*D*R^2 := by
  have hD : 0<D := by linarith [h.hD]
  have hR : 0<R := by linarith [h.hR]
  have hF : 0<F := by linarith [h.wide]
  have ht : D*(136*R^2/F) ≤ 136*R^2 := by
    rw [←mul_div_assoc,div_le_iff₀ hF,mul_comm D];gcongr;exact h.wide
  have ht' : D*(136*R^2/F)^2 ≤ 136^2*R^2 := by
    rw [div_pow,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hF)]
    calc
      _ = 136^2*R^2*(D*R^2) := by ring
      _ ≤ _ := by gcongr;exact h.high
  rw [show (147968000000:ℝ)=8000000*136^2 by norm_num]
  refine h.toFleet.repeat_normalized (by positivity) (by norm_num) ht ht' _ h.grid ?_
  intro X hx Y hy he
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  obtain ⟨hx1,hx2⟩ := h.cbox X hx
  obtain ⟨hy1,hy2⟩ := h.cbox Y hy
  exact ⟨(h.mark X hx).depth_spacing (h.mark Y hy) hD hR h.depth0 hF h.hz
      (h.dmin _ hx) (h.dmax _ hx) (h.dmin _ hy) (h.dmax _ hy) h2,
    (h.mark X hx).hue_spacing (h.mark Y hy) hD hR h.sign hF h.low h.hc h.hfc
      hx1 hx2 hy1 hy2 h1⟩

end Rider

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FramePanel -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


namespace Rider
variable {J : Finset Rider} {D R F K B : ℝ} {C Z M L : ℕ} {σ : ℤ} {S : Finset Ray}

def freight (D R : ℝ) (M L C Z : ℕ) :=
  10^25*(D*R^2)^3*(M:ℝ)^5*L*C*Z*(rayLogs M C)^4

theorem Focus.cost (h : Focus J σ D R K F C Z) (hm : 1≤M) (hl : 1≤L) :
    sampleBound J (hue C σ) (band Z K) M L C Z ≤ freight D R M L C Z := by
  have hD : 0<D := by linarith [h.hD]
  have hM : ((2*M+1:ℕ):ℝ) ≤ 3*M := by exact_mod_cast (show 2*M+1 ≤ 3*M by omega)
  have hL : ((2*L+1:ℕ):ℝ) ≤ 3*L := by exact_mod_cast (show 2*L+1 ≤ 3*L by omega)
  have hs := h.toFleet.card
  have hp := h.packing
  unfold sampleBound
  calc
    _ ≤ (132*D*R^2)^2 * (147968000000*D*R^2) *
        ((3*M:ℝ)*(3*L)*(60000000*C*Z*(M:ℝ)^4*(rayLogs M C)^4)) := by
          unfold repeats at hp ⊢
          gcongr
    _ = (132^2*147968000000*9*60000000)*(D*R^2)^3*(M:ℝ)^5*L*C*Z*(rayLogs M C)^4 := by ring
    _ ≤ _ := by unfold freight;gcongr;norm_num

theorem Focus.estimate (h : Focus J σ D R K F C Z)
    (hl : 1≤L) (hml : L≤M) (hmc : M^2 ≤ C) (hmz : M*L^2 ≤ Z)
    (hc : 16≤C) (hs : Z*L ≤ M*C) (hb : ∀ x ∈ S, RayBox M L x)
    (hB : 0≤B) (hcost : freight D R M L C Z ≤ B^4) :
    HorizontalCap J S (hue C σ) (fun i x => e (depth K i * tilt M L (lean σ i) x))
      (B*Real.exp 160) := by
  have hm := hl.trans hml
  have hF : 0<F := by linarith [h.hD,h.wide]
  have p : Panel J S (hue C σ) (band Z K) M L C Z B :=
    ⟨hm,hl,hml,hmc,h.hz,hmz,hb,(fun i hi => (mem_product.mp (h.grid i hi)).1),
      (fun i hi => (mem_product.mp (h.grid i hi)).2),hB,(h.cost hm hl).trans hcost⟩
  refine p.pencil hc hs (fun i hi => (h.cbox i hi).1) ?_ ?_
  · intro i hi
    exact (hue_ok h.hc (h.cbox i hi).1 (h.cbox i hi).2).2.2
  · intro i hi
    obtain ⟨_,h1,h2⟩ := band_ok h.hz (hF.le.trans (h.dmin i hi)) (h.dmax i hi)
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
