import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.RowSpeed

namespace FullMoment.Affine.HVar
open Polynomial Filter Topology Finset FullMoment.Kummer
open scoped Classical
noncomputable section
variable {D : Polynomial K} {e n : ℕ} {ρ σ : ℝ}


open FullMoment.Forms FullMoment.Forms.Koszul

abbrev LaurRows (e : ℕ) (D : Polynomial K) (n : ℕ) :=
  ↥(oc (laurentDeg (rowDegree e D n)))

abbrev DomRows (e : ℕ) (D : Polynomial K) (n : ℕ) (hr : 1 < ρ) :=
  RV (rowPositive e D n (zero_lt_one.trans hr)) hr

def rowInclude (hr : 1 < ρ) : DomRows e D n hr →ₗ[K] LaurRows e D n where
  toFun x := ⟨x.val,Dom.row_oc x.property hr⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def RowBound (e : ℕ) (D : Polynomial K) (n k : ℕ) (P : ROp (Rows e D n)) : Prop :=
  ∀ r : ℝ, 1 < r → r^k ≤ 3 → ∃ b : ℝ,
    Op (radial (rowWt e D n r) r) (radial (rowWt e D n r) r) b P

variable {k : ℕ} {P : ROp (Rows e D n)}

lemma row_smaller {x : Row (Rows e D n)} {r t : ℝ}
    (hx : Dom (radial (rowWt e D n r) r) x) (ht : 1 < t) (hr : t ≤ r) :
    Dom (radial (rowWt e D n t) t) x := by
  rw [row_radial_weight] at hx ⊢
  obtain ⟨A,hA,hx⟩ := hx
  exact ⟨A,hA,fun z => (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_lt_one.trans ht).le hr _) (norm_nonneg _)).trans (hx z)⟩

def RowBound.toOC (hp : RowBound e D n k P) : Module.End K (LaurRows e D n) where
  toFun x := ⟨P x.val,by
    obtain ⟨r,hr,hk,hx⟩ := OC.row_dom x.property k
    obtain ⟨_,ht⟩ := hp r hr hk
    exact (ht.dom hx).row_oc hr⟩
  map_add' x y := by
    obtain ⟨r,hr,hk,hx⟩ := OC.row_dom x.property k
    obtain ⟨s,hs,_,hy⟩ := OC.row_dom y.property k
    have h := lt_min hr hs
    obtain ⟨_,ht⟩ := hp _ h ((pow_le_pow_left₀ (zero_lt_one.trans h).le (min_le_left _ _) _).trans hk)
    exact Subtype.ext (ht.add (row_smaller hx h (min_le_left _ _))
      (row_smaller hy h (min_le_right _ _)))
  map_smul' a x := by
    obtain ⟨r,hr,hk,hx⟩ := OC.row_dom x.property k
    obtain ⟨_,ht⟩ := hp r hr hk
    exact Subtype.ext (ht.smul a hx)

def RowBound.toRV (hp : RowBound e D n k P) (hr : 1 < ρ) (hk : ρ^k ≤ 3) :
    Module.End K (DomRows e D n hr) :=
  (hp ρ hr hk).choose_spec.toDom (radial_pos (rowPositive e D n (zero_lt_one.trans hr)) hr)
    (radial_pos (rowPositive e D n (zero_lt_one.trans hr)) hr)

lemma RowBound.realize (hp : RowBound e D n k P) (hr : 1 < ρ) (hk : ρ^k ≤ 3)
    (x : DomRows e D n hr) :
    (hp.toRV hr hk x).val = (hp.toOC (rowInclude hr x)).val := rfl

lemma rowInclude_injective (hr : 1 < ρ) :
    Function.Injective (rowInclude (e:=e) (D:=D) (n:=n) hr) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : LaurRows e D n => x.val) h)

end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Polynomial Filter Topology Finset FullMoment.Kummer
open scoped Classical
noncomputable section
variable {D : Polynomial K} {e n : ℕ} {ρ σ : ℝ}


open FullMoment.Forms FullMoment.Forms.Koszul

variable {J : Type} [Fintype J] {B : Finset J} {w : Order J}

lemma flat_from_pairs {V : Type} [AddCommGroup V] [Module K V]
    {E : J → Module.End K V}
    (h : ∀ i ∈ B, ∀ j ∈ B, ∀ x, E i (E j x) = E j (E i x)) :
    Flat w B E := by
  intro x s hs
  let f (i j : J) := if i = j then 0 else
    (sign w (s.erase i) i * sign w ((s.erase i).erase j) j) •
      E i (E j (x ((s.erase i).erase j)))
  have hsum : delta w E (delta w E x) s = ∑ i ∈ s, ∑ j ∈ s, f i j := by
    simp only [delta_apply,map_sum,map_smul,smul_sum,smul_smul]
    refine sum_congr rfl fun i hi => ?_
    rw [← add_sum_erase s (f i) hi,show f i i = 0 by simp [f],zero_add]
    refine sum_congr rfl fun j hj => ?_
    simp only [f,ite_eq_right (mem_erase.mp hj).1.symm]
  have hswap (i : J) (hi : i ∈ s) (j : J) (hj : j ∈ s) : f i j = -f j i := by
    by_cases hij : i = j
    · simp [f,hij]
    have hs' := sign_swap w (S := (s.erase i).erase j) (i:=j) (j:=i)
      (notMem_erase _ _) (fun h => notMem_erase _ _ (mem_of_mem_erase h)) (Ne.symm hij)
    rw [insert_erase (mem_erase.mpr ⟨(Ne.symm hij),hj⟩),erase_right_comm,
      insert_erase (mem_erase.mpr ⟨hij,hi⟩)] at hs'
    simp only [f,ite_eq_right hij,ite_eq_right (Ne.symm hij)]
    rw [erase_right_comm,hs',neg_smul,h i (hs hi) j (hs hj)]
  rw [hsum]
  have hh : (∑ i ∈ s, ∑ j ∈ s, f i j) = -(∑ i ∈ s, ∑ j ∈ s, f i j) := by
    refine sum_comm.trans ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => hswap i hi j hj
  have hz : (2 : K) • (∑ i ∈ s, ∑ j ∈ s, f i j) = 0 := by
    rw [two_smul,← eq_neg_iff_add_eq_zero]; exact hh
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

def adjustEuler {V : Type} [AddCommGroup V] [Module K V]
    (E : J → Module.End K V) (h : J) (q : ℤ) (i : J) : Module.End K V :=
  E i + (if i = h then (q : K) else 0) • LinearMap.id

lemma flat_adjust {V : Type} [AddCommGroup V] [Module K V]
    {E : J → Module.End K V} (he : Flat w B E) (h : J) (q : ℤ) :
    Flat w B (adjustEuler E h q) := by
  apply flat_from_pairs
  intro i hi j hj x
  simp only [adjustEuler,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    map_add,map_smul,smul_add]
  rw [he.commute hi hj,smul_comm (if i = h then (q : K) else 0)]
  abel

end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Polynomial Filter Topology Finset FullMoment.Kummer
open scoped Classical
noncomputable section
variable {D : Polynomial K} {e n : ℕ} {ρ σ : ℝ}


open FullMoment.Forms FullMoment.Forms.Koszul

variable {J I : Type} [Fintype J] {B : Finset J} {w : Order J} {d : I → ℕ}

abbrev LV (d : I → ℕ) := ↥(oc (laurentDeg d))
abbrev PV (d : I → ℕ) := ↥(oc (lineDeg d))

def blockRight (x : LV d) (q : ℤ) : PV d :=
  ⟨fun z => x.val (z.1,q+z.2),
    (show OC (laurentDeg d) x.val from x.property).select
      (e := lineDeg d) (fun z => (z.1,q+z.2)) q.natAbs
        (by intro z; simp only [lineDeg,laurentDeg]; omega)⟩

def Matches (x : LV d) (y : PV d) (q : ℤ) (k : ℕ) : Prop :=
  ∀ i, x.val (i,q+k) = y.val (i,k)

lemma flat_transfer {E : J → Module.End K (PV d)} {F : J → Module.End K (LV d)}
    (he : Flat w B E) (h : J)
    (pair : ∀ j ∈ B, ∀ (x : LV d) (y : PV d) (q : ℤ) (k : ℕ),
      Matches x y q k → Matches x y q (k+1) →
      Matches (F j x) (adjustEuler E h q j y) q (k+1)) :
    Flat w B F := by
  apply flat_from_pairs
  intro i hi j hj x
  apply Subtype.ext
  funext z
  let q := z.2 - 2
  let y := blockRight x q
  have hm (k : ℕ) : Matches x y q k := fun _ => rfl
  have hh := pair i hi _ _ q 1 (pair j hj _ _ q 0 (hm 0) (hm 1))
    (pair j hj _ _ q 1 (hm 1) (hm 2)) z.1
  have hh' := pair j hj _ _ q 1 (pair i hi _ _ q 0 (hm 0) (hm 1))
    (pair i hi _ _ q 1 (hm 1) (hm 2)) z.1
  rw [(flat_adjust he h q).commute hi hj] at hh
  have hq : q + ((1+1:ℕ) : ℤ) = z.2 := by unfold q; omega
  rw [hq] at hh hh'
  exact hh.trans hh'.symm

end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Polynomial Filter Topology Finset FullMoment.Kummer
open scoped Classical
noncomputable section
variable {D : Polynomial K} {e n : ℕ} {ρ σ : ℝ}

variable {S U : Polynomial K} {M N l : ℕ} {A : Fin (e-1) → BiPoly}
    {π : K} {a : TBlock.Primary D.natDegree} {hd : Mono D}

open FullMoment.Forms FullMoment.Forms.Koszul

variable {J : Type} {h : J} {tag : Fin n → J}

structure RowInfo (hd : Mono D) (e M : ℕ) (S U : Polynomial K) (N : ℕ)
    (A : Fin (e-1) → BiPoly) (l : ℕ) (a : TBlock.Primary D.natDegree) : Prop where
  unit : Bound U 1
  err : Bound (D^N-S*U) (1/3)
  coeff : ∀ j i, Bound ((A j).coeff i) 1
  grad : GradBound hd M l a
  pos : 0 < M
  width : 0 < l
  step : M+1 = D.natDegree*l

def timeFlow (π : K) (hd : Mono D) (e M : ℕ) (S U : Polynomial K) (N : ℕ)
    (A : Fin (e-1) → BiPoly) (n : ℕ) (i : Fin n) : ROp (Rows e D n) :=
  fun x => liftHRow (rowReg hd e S U N A n i) x + π • slideH 1 (liftHRow (rowDir hd e M n i) x)

lemma timeFlow_eq (hπ : π ≠ 0) (hd : Mono D) (e M : ℕ) (S U : Polynomial K) (N : ℕ)
    (A : Fin (e-1) → BiPoly) (n : ℕ) (i : Fin n) (x : Row (Rows e D n)) :
    timeFlow π hd e M S U N A n i x = π • slideH 1 (scaledDir π hd e M S U N A n i x) := by
  funext z
  simp only [timeFlow,scaledDir,slideH,Pi.add_apply,Pi.smul_apply,
    show z.2-1-(-1) = z.2 by omega,smul_eq_mul,mul_add,← mul_assoc,mul_inv_cancel₀ hπ,one_mul]
  rw [add_comm]

lemma eulerH_eq (π : K) (hd : Mono D) (e M n : ℕ) (c : K) (x : Row (Rows e D n)) :
    eulerH π (potential hd e M n + c • id) x =
      radialEuler x + hPotential π hd e M n x + (π*c) • slideH 1 x := by
  funext z
  simp only [eulerH,Pi.add_apply,Pi.smul_apply,id_eq,radialEuler,hPotential,slideH,liftHRow,
    smul_eq_mul,mul_add,mul_assoc,add_assoc]

def flow (h : J) (tag : Fin n → J) (π : K) (hd : Mono D) (e M : ℕ) (S U : Polynomial K)
    (N : ℕ) (A : Fin (e-1) → BiPoly) (c : K) (j : J) : ROp (Rows e D n) :=
  if j = h then eulerH π (potential hd e M n + c • id)
  else Function.extend tag (timeFlow π hd e M S U N A n) (fun _ => 0) j

lemma flow_h (c : K) :
    flow h tag π hd e M S U N A c h = eulerH π (potential hd e M n + c • id) :=
  ite_eq_left rfl

lemma flow_t (ht : Function.Injective tag) (hne : ∀ i, tag i ≠ h) (c : K) (i : Fin n) :
    flow h tag π hd e M S U N A c (tag i) = timeFlow π hd e M S U N A n i := by
  rw [flow,ite_eq_right (hne i)]
  exact ht.extend_apply _ _ _

variable (r : RowInfo hd e M S U N A l a)
include r

lemma RowInfo.flow_bound (π : K) (ht : Function.Injective tag)
    (hne : ∀ i, tag i ≠ h) (c : K) (j : J) :
    RowBound e D n (TBlock.regDegree D S U N e A) (flow h tag π hd e M S U N A c j) := by
  intro z hz hk
  have hz' := zero_lt_one.trans hz
  have hw := rowPositive e D n hz'
  by_cases hj : j = h
  · subst j
    rw [flow_h]
    have hh := ((radialEuler_op hw hz).plus (hPotential_op π hd e M n hz) (radial_pos hw hz)).plus
      ((slideH_op hw hz 1).scale (π*c)) (radial_pos hw hz)
    exact ⟨_,hh.congr (radial_pos hw hz) (fun x _ => (eulerH_eq π hd e M n c x).symm)⟩
  by_cases htag : ∃ i, tag i = j
  · obtain ⟨i,rfl⟩ := htag
    rw [flow_t ht hne]
    have h1 := (rowReg_op hd r.unit r.err r.coeff hz hk n i).liftHRow hz'
    have h2 := (rowDir_op e r.grad r.pos r.width r.step hz.le n i).liftHRow hz'
    exact ⟨_,h1.plus (((slideH_op hw hz 1).comp h2).scale π) (radial_pos hw hz)⟩
  simp only [flow,ite_eq_right hj,Function.extend,dite_eq_right htag]
  exact ⟨_,Op.opZero _ _⟩

lemma RowInfo.rowDir_oc (i : Fin n) {x : Rows e D n → K}
    (hx : OC (rowDegree e D n) x) : OC (rowDegree e D n) (rowDir hd e M n i x) := by
  obtain ⟨z,hz,_,hx'⟩ := hx.row_dom_zero 0
  exact ((rowDir_op e r.grad r.pos r.width r.step hz.le n i).dom hx').row_oc_zero hz

lemma RowInfo.rowDir_zero (i : Fin n) : rowDir hd e M n i 0 = 0 :=
  (rowDir_op e r.grad r.pos r.width r.step (ρ:=1) le_rfl n i).zero

lemma RowInfo.rowReg_zero (i : Fin n) : rowReg hd e S U N A n i 0 = 0 := by
  obtain ⟨z,hz,hk,_⟩ := OC.row_dom_zero (x := (0 : Rows e D n → K))
    (OC.zero (rowDegree e D n)) (TBlock.regDegree D S U N e A)
  exact (rowReg_op hd r.unit r.err r.coeff hz hk n i).zero

end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Polynomial Filter Topology Finset FullMoment.Kummer
open scoped Classical
noncomputable section
variable {D : Polynomial K} {e n : ℕ} {ρ σ : ℝ}

variable {S U : Polynomial K} {M N l : ℕ} {A : Fin (e-1) → BiPoly}
    {π : K} {a : TBlock.Primary D.natDegree} {hd : Mono D}

open FullMoment.Forms FullMoment.Forms.Koszul

variable {J : Type} [Fintype J] {h : J} {tag : Fin n → J} {B : Finset J} {w : Order J}
    {c : K} {E : J → Module.End K (PosRows e D n)}
    {F : J → Module.End K (LaurRows e D n)}

variable (r : RowInfo hd e M S U N A l a)
include r

omit [Fintype J] in
lemma RowInfo.tdir (hp : PositiveRows h tag π hd e M S A c E)
    (i : Fin n) (x : PosRows e D n) (k : ℕ) :
    (fun j => (E (tag i) x).val (j,k)) =
    rowReg hd e S U N A n i (fun j => x.val (j,k)) + beforeDir π hd e M n i x.val k := by
  have hslice (y : PosRows e D n) (t : ℕ) :
      OC (rowDegree e D n) (fun j => y.val (j,t)) :=
    (show OC (lineDeg (rowDegree e D n)) y.val from y.property).select
      (e := rowDegree e D n) (fun j => (j,t)) 0 (by simp [lineDeg])
  refine rowSolution hd r.unit r.err i (hslice x k) (hslice _ k) ?_ (hp.tdir i x k)
  unfold beforeDir
  split
  · exact OC.zero _
  · exact (r.rowDir_oc i (hslice x _)).const _

omit [Fintype J] in
lemma RowInfo.map_t (hp : PositiveRows h tag π hd e M S A c E)
    (i : Fin n) (x : PosRows e D n) :
    timeFlow π hd e M S U N A n i (posH x.val) = posH (E (tag i) x).val := by
  funext z
  simp only [timeFlow,liftHRow,slideH,Pi.add_apply,Pi.smul_apply,smul_eq_mul,posH]
  by_cases hz : z.2 < 0
  · simp only [ite_eq_left hz,ite_eq_left (show z.2-1 < 0 by omega)]
    rw [show (fun _ : Rows e D n => (0:K)) = 0 by rfl,r.rowReg_zero,r.rowDir_zero]
    simp
  have he := congrFun (r.tdir hp i x z.2.toNat) z.1
  simp only [beforeDir,Pi.add_apply] at he
  rw [ite_eq_right hz,he]
  by_cases hz' : z.2 = 0
  · simp only [ite_eq_right hz,ite_eq_left (show z.2-1 < 0 by omega),
      ite_eq_left (show z.2.toNat = 0 by omega)]
    rw [show (fun _ : Rows e D n => (0:K)) = 0 by rfl,r.rowDir_zero]
    simp
  · simp only [ite_eq_right hz,ite_eq_right (show ¬z.2-1 < 0 by omega),
      ite_eq_right (show ¬z.2.toNat = 0 by omega),
      show (z.2-1).toNat = z.2.toNat-1 by omega,Pi.smul_apply,smul_eq_mul]

lemma RowInfo.transfer (ht : Function.Injective tag) (hne : ∀ i, tag i ≠ h)
    (hB : ∀ j, j ∈ B ↔ j = h ∨ ∃ i, tag i = j)
    (hp : PositiveRows h tag π hd e M S A c E) (hf : Flat w B E)
    (hF : ∀ j x, (F j x).val = flow h tag π hd e M S U N A c j x.val) :
    Flat w B F := by
  apply flat_transfer hf h
  intro j hj x y q k h₀ h₁ z
  have h0 : (fun i => x.val (i,q+k)) = (fun i => y.val (i,k)) := funext h₀
  have h1 : (fun i => x.val (i,q+((k+1:ℕ):ℤ))) = (fun i => y.val (i,k+1)) := funext h₁
  have h2 : q+((k+1:ℕ):ℤ)-1 = q+k := by omega
  have h3 : x.val (z,q+((k+1:ℕ):ℤ)) = y.val (z,k+1) := h₁ z
  rcases (hB j).mp hj with rfl | ⟨i,rfl⟩
  · simp only [hF,flow_h,eulerH,h3,h2,h0,adjustEuler,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.id_apply,ite_true]
    change _ = (E _ y).val (z,k+1) + (q:K)*y.val (z,k+1)
    rw [hp.hdir,positiveEuler,ite_eq_right (Nat.succ_ne_zero k),Nat.add_sub_cancel,
      Int.cast_add,Int.cast_natCast]
    ring
  · rw [hF,flow_t ht hne,timeFlow]
    simp only [Pi.add_apply,Pi.smul_apply,slideH,liftHRow,h2,h0,h1,adjustEuler,
      ite_eq_right (hne i),zero_smul,add_zero]
    have hm := congrFun (r.tdir hp i y (k+1)) z
    simp only [beforeDir,ite_eq_right (Nat.succ_ne_zero k),Nat.add_sub_cancel,Pi.add_apply,
      Pi.smul_apply] at hm
    exact hm.symm

omit [Fintype J] in
lemma RowInfo.extension (ht : Function.Injective tag) (hne : ∀ i, tag i ≠ h)
    (hB : ∀ j, j ∈ B ↔ j = h ∨ ∃ i, tag i = j)
    (hπ : ‖π‖^2 = (3:ℝ)⁻¹) (hc : ‖c‖ ≤ 1) (hp : PositiveRows h tag π hd e M S A c E)
    (hF : ∀ j x, (F j x).val = flow h tag π hd e M S U N A c j x.val) :
    Extension B h E F (posMap (rowDegree e D n)) := by
  have hb : BandOp (rowDegree e D n) (potential hd e M n + c • id) :=
    band_potential_const hd e M n c hc
  refine pos_extension hb hπ ((hB h).mpr (Or.inl rfl)) hp.hdir ?_ ?_
  · intro y; rw [hF,flow_h]
  intro j hj x
  obtain ⟨i,rfl⟩ := ((hB j).mp (mem_of_mem_erase hj)).resolve_left (mem_erase.mp hj).1
  rw [hF,flow_t ht hne]
  exact r.map_t hp i x

end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Polynomial Filter Topology Finset FullMoment.Kummer
open scoped Classical
noncomputable section
variable {D : Polynomial K} {e n : ℕ} {ρ σ : ℝ}

variable {S U : Polynomial K} {M N l : ℕ} {A : Fin (e-1) → BiPoly}
    {π : K} {a : TBlock.Primary D.natDegree} {hd : Mono D}

open FullMoment.Forms FullMoment.Forms.Koszul

variable {J : Type} [Fintype J] {h : J} {tag : Fin n → J} {B : Finset J} {w : Order J}

theorem rows_frame {E : K → J → Module.End K (PosRows e D n)}
    (htag : Function.Injective tag) (hne : ∀ i, tag i ≠ h)
    (hB : ∀ j, j ∈ B ↔ j = h ∨ ∃ i, tag i = j)
    (hπ : ‖π‖^2 = (3:ℝ)⁻¹) (hu : Bound U 1) (he : Bound (D^N-S*U) (1/3))
    (ha : ∀ j i, Bound ((A j).coeff i) 1) (hg : GradBound hd M l a)
    (hm : 0 < M) (hl : 0 < l) (hn : M+1 = D.natDegree*l)
    (hr : 1 < ρ) (hk : ρ^TBlock.regDegree D S U N e A ≤ 3)
    (ht : ‖π‖⁻¹ * ρ^(TBlock.regDegree D S U N e A+1) < ρ^(M+1))
    (hf : ∀ c, Flat w B (E c)) (hp : ∀ c, PositiveRows h tag π hd e M S A c (E c)) :
    ∃ (L F : J → ROp (Rows e D n)) (Q : ROp (Rows e D n))
        (R : K → J → Module.End K (DomRows e D n hr))
        (T : K → J → Module.End K (LaurRows e D n)),
      (∀ i, L (tag i) = liftHRow (rowMain e D a l n i)) ∧
      Frame h B w (rowPositive e D n (zero_lt_one.trans hr)) hr π (ρ^(M+1)) L F Q R ∧
      (∀ c, Flat w B (T c)) ∧
      (∀ c, ‖c‖ ≤ 1 → Extension B h (E c) (T c) (posMap _)) ∧
      (∀ c j x, (R c j x).val = (T c j (rowInclude hr x)).val) := by
  let r : RowInfo hd e M S U N A l a := ⟨hu,he,ha,hg,hm,hl,hn⟩
  let L : J → ROp (Rows e D n) :=
    Function.extend tag (fun i => liftHRow (rowMain e D a l n i)) (fun _ => 0)
  let F : J → ROp (Rows e D n) :=
    Function.extend tag (scaledDir π hd e M S U N A n) (fun _ => 0)
  have hL (i : Fin n) : L (tag i) = liftHRow (rowMain e D a l n i) := htag.extend_apply _ _ _
  have hF (i : Fin n) : F (tag i) = scaledDir π hd e M S U N A n i := htag.extend_apply _ _ _
  let R := fun c j => (r.flow_bound π htag hne c j).toRV hr hk
  let T := fun c j => (r.flow_bound π htag hne c j).toOC
  have hT (c : K) (j : J) (x : LaurRows e D n) :
      (T c j x).val = flow h tag π hd e M S U N A c j x.val := rfl
  have hR (c : K) (j : J) (x : DomRows e D n hr) :
      (R c j x).val = flow h tag π hd e M S U N A c j x.val := rfl
  have hflat (c : K) : Flat w B (T c) := r.transfer htag hne hB (hp c) (hf c) (hT c)
  have here (j : J) (hj : j ∈ B.erase h) : ∃ i, tag i = j :=
    ((hB j).mp (mem_of_mem_erase hj)).resolve_left (mem_erase.mp hj).1
  refine ⟨L,F,hPotential π hd e M n,R,T,hL,?_,hflat,
    fun c hc => r.extension htag hne hB hπ hc (hp c) (hT c),fun _ _ _ => rfl⟩
  refine ⟨?_,?_,?_,⟨_,hPotential_op π hd e M n hr⟩,
    fun x _ => hPotential_shift π hd e M n x,?_,?_⟩
  · intro c
    apply flat_from_pairs
    intro i hi j hj x
    apply rowInclude_injective hr
    exact (hflat c).commute hi hj (rowInclude hr x)
  · intro j hj
    obtain ⟨i,rfl⟩ := here j hj
    rw [hL,hF]
    exact scaledDir_error hu he ha hg hm hr hk ht n i
  · intro j hj x _
    obtain ⟨i,rfl⟩ := here j hj
    rw [hF]
    exact scaledDir_shift π hd e M S U N A n i x
  · intro c j hj x
    obtain ⟨i,rfl⟩ := here j hj
    rw [hR,flow_t htag hne,hF]
    exact timeFlow_eq (pi_ne hπ) hd e M S U N A n i x.val
  · intro c x
    rw [hR,flow_h]
    exact eulerH_eq π hd e M n c x.val

end
end FullMoment.Affine.HVar
