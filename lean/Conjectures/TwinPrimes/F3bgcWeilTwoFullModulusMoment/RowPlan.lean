import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.SpeedVW
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Frame
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.SameRadius

namespace FullMoment.Affine.HVar
open Filter Topology Finset
open scoped Classical
noncomputable section

variable {I : Type}

def Rows (e : ℕ) (D : Polynomial K) : ℕ → Type
  | 0 => Unit
  | n+1 => XCore (Rows e D n) e D

def rowDegree (e : ℕ) (D : Polynomial K) : ∀ n, Rows e D n → ℕ
  | 0 => fun _ => 0
  | n+1 => xDeg (rowDegree e D n) e D

def rowWeight (e : ℕ) (D : Polynomial K) : ∀ n, Rows e D n → ℕ
  | 0 => fun _ => 0
  | n+1 => tCharge (fun z : Rows e D n × Fin (e-1) => rowWeight e D n z.1) D

def liftRow (e : ℕ) (D : Polynomial K) (P : (I → K) → I → K)
    (f : XCore I e D → K) (z : XCore I e D) : K :=
  P (fun i => f (((i,z.1.1.2),z.1.2),z.2)) z.1.1.1


end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Filter Topology Finset TBlock
open scoped Classical
noncomputable section

variable {I J U V W : Type} {σ ρ : ℝ}

def relabel (u : I ≃ J) (v : U ≃ V) (F : (J → K) → V → K) (x : I → K) : U → K :=
  F (x ∘ u.symm) ∘ v

variable {a : I → ℝ} {b : U → ℝ} {a' : J → ℝ} {b' : V → ℝ}

lemma Op.relabel {F : (J → K) → V → K} (h : Op a' b' σ F)
    {u : I ≃ J} {v : U ≃ V} (hu : ∀ i, a i = a' (u i)) (hv : ∀ j, b j = b' (v j)) :
    Op a b σ (relabel u v F) := by
  have hl : Op a a' 1 (fun x => x ∘ u.symm) := by
    refine ⟨zero_le_one,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
    intro A x _ hx j
    simpa only [Function.comp_apply,hu,u.apply_symm_apply,one_mul] using hx (u.symm j)
  have hr : Op b' b 1 (fun x => x ∘ v) := by
    refine ⟨zero_le_one,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
    intro A x _ hx i
    rw [hv,one_mul]
    exact hx (v i)
  have hh := hr.comp (h.comp hl)
  rw [one_mul,mul_one] at hh
  exact hh

lemma Dom.relabel {u : I ≃ J} (hu : ∀ i, a i = a' (u i))
    {x : I → K} (hx : Dom a x) : Dom a' (x ∘ u.symm) := by
  obtain ⟨A,hA,hx⟩ := hx
  refine ⟨A,hA,fun j => ?_⟩
  simpa only [Function.comp_apply,hu,u.apply_symm_apply] using hx (u.symm j)

lemma Split.relabel {F κ : (J → K) → J → K} {η : (V → K) → J → K}
    {P : (J → K) → V → K} (h : Split a' b' F σ κ η P)
    {u : I ≃ J} {v : U ≃ V} (hu : ∀ i, a i = a' (u i)) (hv : ∀ j, b j = b' (v j)) :
    Split a b (relabel u u F) σ (relabel u u κ) (relabel v u η) (relabel u v P) := by
  refine ⟨h.pos,h.main.relabel hu hu,h.back.relabel hu hu,h.incl.relabel hv hu,
    h.proj.relabel hu hv,?_,?_,?_,?_,?_⟩
  · intro x hx
    funext i
    simp only [HVar.relabel,Function.comp_def,u.apply_symm_apply]
    simpa only [Function.comp_def,u.symm_apply_apply] using
      congrFun (h.back_main (hx.relabel hu)) (u i)
  · intro x hx
    funext i
    simp only [HVar.relabel,Function.comp_def,u.apply_symm_apply]
    exact congrFun (h.back_incl (hx.relabel hv)) (u i)
  · intro x hx
    funext i
    simp only [HVar.relabel,Function.comp_def,u.apply_symm_apply]
    exact congrFun (h.proj_main (hx.relabel hu)) (v i)
  · intro x hx
    funext i
    simp only [HVar.relabel,Function.comp_def,u.apply_symm_apply]
    simpa only [Function.comp_def,v.symm_apply_apply] using
      congrFun (h.proj_incl (hx.relabel hv)) (v i)
  · intro x hx
    funext i
    simp only [HVar.relabel,Function.comp_def,u.apply_symm_apply,v.apply_symm_apply,Pi.add_apply]
    simpa only [Function.comp_def,u.symm_apply_apply,Pi.add_apply] using
      congrFun (h.decomp (hx.relabel hu)) (u i)

def rowMain (e : ℕ) (D : Polynomial K) (a : Primary D.natDegree) (l : ℕ) :
    ∀ n, Fin n → (Rows e D n → K) → Rows e D n → K
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.lastCases (TBlock.main a l)
      (fun j => liftRow e D (rowMain e D a l n j)) i

lemma rowMain_last (e : ℕ) (D : Polynomial K) (a : Primary D.natDegree) (l n : ℕ) :
    rowMain e D a l (n+1) (Fin.last n) = (TBlock.main a l : (XCore _ e D → K) → _) := by
  rw [rowMain]
  exact Fin.lastCases_last (motive := fun _ : Fin (n+1) => (Rows e D (n+1) → K) → Rows e D (n+1) → K)

lemma rowMain_cast (e : ℕ) (D : Polynomial K) (a : Primary D.natDegree) (l : ℕ)
    {n : ℕ} (i : Fin n) :
    rowMain e D a l (n+1) i.castSucc = liftRow e D (rowMain e D a l n i) := by
  rw [rowMain]
  exact Fin.lastCases_castSucc (motive := fun _ : Fin (n+1) => (Rows e D (n+1) → K) → Rows e D (n+1) → K) i

def slice (u : V ≃ I × W) (T : (I → K) → I → K) (x : V → K) (v : V) : K :=
  T (fun i => x (u.symm (i,(u v).2))) (u v).1

lemma Op.slice {w : V → ℝ} {T : (I → K) → I → K}
    (ht : Op a a σ T) (u : V ≃ I × W) {b : W → ℝ} (hb : ∀ j, 0 < b j)
    (hw : ∀ v, w v = a (u v).1 * b (u v).2) :
    Op w w σ (slice u T) := by
  have hl {x : V → K} {A : ℝ} (hx : Size w x A) (j : W) :
      Size a (fun i => x (u.symm (i,j))) (A / b j) := by
    intro i
    rw [le_div_iff₀ (hb j),mul_assoc]
    simpa only [hw,u.apply_symm_apply] using hx (u.symm (i,j))
  have hd {x : V → K} (hx : Dom w x) (j : W) :
      Dom a (fun i => x (u.symm (i,j))) := by
    obtain ⟨A,hA,hx⟩ := hx
    exact (hl hx j).dom (div_nonneg hA (hb _).le)
  refine ⟨ht.nonneg,?_,?_,?_⟩
  · intro x y hx hy
    funext v
    exact congrFun (ht.add (hd hx (u v).2) (hd hy (u v).2)) (u v).1
  · intro c x hx
    funext v
    exact congrFun (ht.smul c (hd hx (u v).2)) (u v).1
  · intro A x hA hx v
    rw [hw,← mul_assoc,← le_div_iff₀ (hb _),mul_div_assoc]
    exact ht.bound (div_nonneg hA (hb _).le) (hl hx (u v).2) (u v).1

def liftHRow (T : (I → K) → I → K) (x : Row I) (v : I × ℤ) : K :=
  T (fun i => x (i,v.2)) v.1

lemma Op.liftHRow {T : (I → K) → I → K} (ht : Op a a σ T) (hρ : 0 < ρ) :
    Op (radial a ρ) (radial a ρ) σ (liftHRow T) :=
  ht.slice (Equiv.refl _) (b := fun h : ℤ => ρ^h.natAbs) (fun _ => pow_pos hρ _) (fun _ => rfl)

def xInner (I : Type) (e : ℕ) (D : Polynomial K) :
    XCore I e D ≃ I × XCore Unit e D where
  toFun z := (z.1.1.1,((((),z.1.1.2),z.1.2),z.2))
  invFun z := (((z.1,z.2.1.1.2),z.2.1.2),z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma Op.liftRow {T : (I → K) → I → K} (ht : Op a a σ T)
    (e : ℕ) (D : Polynomial K) (hρ : 0 < ρ) :
    Op (wt (fun z : I × Fin (e-1) => a z.1) ρ D.natDegree)
      (wt (fun z : I × Fin (e-1) => a z.1) ρ D.natDegree) σ (liftRow e D T) :=
  ht.slice (xInner I e D) (b := fun z => ρ^deg z.1.2 z.2) (fun _ => pow_pos hρ _) (fun _ => rfl)


end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Filter Topology Finset TBlock
open scoped Classical
noncomputable section

variable {I J U V W : Type} {σ ρ : ℝ} {d e l n : ℕ} {D : Polynomial K}

def rowWt (e : ℕ) (D : Polynomial K) (n : ℕ) (ρ : ℝ) (i : Rows e D n) : ℝ :=
  ρ ^ rowWeight e D n i

lemma rowWt_step (e : ℕ) (D : Polynomial K) (n : ℕ) (ρ : ℝ) :
    rowWt e D (n+1) ρ =
      wt (fun z : Rows e D n × Fin (e-1) => rowWt e D n ρ z.1) ρ D.natDegree := by
  funext i
  change ρ^(rowWeight e D n i.1.1.1 + deg i.1.2 i.2) = _
  rw [pow_add]
  rfl

lemma rowMain_op (e : ℕ) (D : Polynomial K) (a : Primary D.natDegree)
    (hl : 0 < l) (hρ : 0 < ρ) (n : ℕ) (i : Fin n) :
    Op (rowWt e D n ρ) (rowWt e D n ρ) (ρ^(D.natDegree*l)) (rowMain e D a l n i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [rowWt_step]
    induction i using Fin.lastCases with
    | last =>
      rw [rowMain_last]
      exact main_op a hl (fun _ => pow_pos hρ _) hρ
    | cast i =>
      rw [rowMain_cast]
      exact (ih i).liftRow e D hρ

abbrev Side (W : Type) (e d l : ℕ) := ((Fin (e-1) × Fin d) × LowZ d l) × W
abbrev AuxRow (I W : Type) (e : ℕ) := ((I × Fin (e-1)) × W) × ℤ

def highChart (u : V ≃ XCore I e D × W) : V × ℤ ≃ Coord (AuxRow I W e) D.natDegree where
  toFun z := (((((u z.1).1.1.1,(u z.1).2),z.2),(u z.1).1.1.2),(u z.1).1.2)
  invFun z := (u.symm (((z.1.1.1.1,z.1.2),z.2),z.1.1.1.2),z.1.1.2)
  left_inv z := by simp
  right_inv z := by simp

def lowChart (I W : Type) (e d l : ℕ) :
    (I × Side W e d l) × ℤ ≃ Low (AuxRow I W e) d l where
  toFun z := (((((z.1.1,z.1.2.1.1.1),z.1.2.2),z.2),z.1.2.1.1.2),z.1.2.1.2)
  invFun z := ((z.1.1.1.1.1,(((z.1.1.1.1.2,z.1.2),z.2),z.1.1.1.2)),z.1.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def sideWt (b : W → ℝ) (ρ : ℝ) (z : Side W e d l) : ℝ :=
  ρ^deg z.1.1.2 z.1.2.val * b z.2

def auxWt (a : I → ℝ) (b : W → ℝ) (ρ : ℝ) (z : AuxRow I W e) : ℝ :=
  a z.1.1.1 * b z.1.2 * ρ^z.2.natAbs

variable {a : I → ℝ} {b : W → ℝ} {w : V → ℝ}

lemma sideWt_pos (hb : ∀ j, 0 < b j) (hρ : 0 < ρ) (z : Side W e d l) : 0 < sideWt b ρ z :=
  mul_pos (pow_pos hρ _) (hb _)

lemma auxWt_pos (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hρ : 0 < ρ)
    (z : AuxRow I W e) : 0 < auxWt a b ρ z :=
  mul_pos (mul_pos (ha _) (hb _)) (pow_pos hρ _)

lemma highChart_wt (u : V ≃ XCore I e D × W)
    (hw : ∀ v, w v = wt (fun p => a p.1) ρ D.natDegree (u v).1 * b (u v).2)
    (z : V × ℤ) :
    radial w ρ z = wt (auxWt a b ρ) ρ D.natDegree (highChart u z) := by
  simp only [radial,wt,hw,auxWt,highChart,Equiv.coe_fn_mk]
  ring

lemma lowChart_wt (a : I → ℝ) (b : W → ℝ) (ρ : ℝ) (z : (I × Side W e d l) × ℤ) :
    radial (fun v : I × Side W e d l => a v.1 * sideWt b ρ v.2) ρ z =
      lowWt (auxWt a b ρ) ρ d l (lowChart I W e d l z) := by
  simp only [radial,lowWt,wt,auxWt,sideWt,lowChart,Equiv.coe_fn_mk]
  ring

def rowIncl (u : V ≃ XCore I e D × W) (l : ℕ) :
    Row (I × Side W e D.natDegree l) → Row V :=
  relabel (lowChart I W e D.natDegree l) (highChart u) (incl D.natDegree l)

lemma chart_main (u : V ≃ XCore I e D × W) (c : Primary D.natDegree) (l : ℕ) :
    relabel (highChart u) (highChart u) (TBlock.main c l) =
      liftHRow (slice u (TBlock.main c l)) := rfl

lemma chart_split (u : V ≃ XCore I e D × W) (c : Primary D.natDegree)
    (hl : 0 < l) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hρ : 0 < ρ)
    (hw : ∀ v, w v = wt (fun p => a p.1) ρ D.natDegree (u v).1 * b (u v).2) :
    ∃ κ P, Split (radial w ρ)
      (radial (fun v : I × Side W e D.natDegree l => a v.1 * sideWt b ρ v.2) ρ)
      (liftHRow (slice u (TBlock.main c l))) (ρ^(D.natDegree*l)) κ (rowIncl u l) P := by
  have hs := split_main c hl (auxWt_pos (e := e) ha hb hρ) hρ
  exact ⟨_,_,hs.relabel (highChart_wt u hw) (lowChart_wt a b ρ)⟩

lemma rowIncl_apply (u : V ≃ XCore I e D × W) (l : ℕ)
    (x : Row (I × Side W e D.natDegree l)) (z : V × ℤ) :
    rowIncl u l x z =
      if h : (u z.1).1.2 ∈ Ico (-((D.natDegree*l:ℕ):ℤ)) (l:ℤ)
      then x (((u z.1).1.1.1.1,((((u z.1).1.1.1.2,(u z.1).1.1.2),⟨(u z.1).1.2,h⟩),(u z.1).2)),z.2)
      else 0 := rfl

lemma rowIncl_shift (u : V ≃ XCore I e D × W) (l : ℕ)
    (x : Row (I × Side W e D.natDegree l)) :
    rowIncl u l (slideH 1 x) = slideH 1 (rowIncl u l x) := by
  funext z
  simp only [slideH,rowIncl_apply]

lemma rowIncl_euler (u : V ≃ XCore I e D × W) (l : ℕ)
    (x : Row (I × Side W e D.natDegree l)) :
    rowIncl u l (radialEuler x) = radialEuler (rowIncl u l x) := by
  funext z
  simp only [radialEuler,rowIncl_apply]
  split <;> simp

lemma rowIncl_old (u : V ≃ XCore I e D × W) (l : ℕ)
    (T : (I → K) → I → K) (hT : T 0 = 0) (x : Row (I × Side W e D.natDegree l)) :
    liftHRow (slice u (liftRow e D T)) (rowIncl u l x) =
      rowIncl u l (liftHRow (slice (Equiv.refl _) T) x) := by
  funext z
  simp only [rowIncl_apply,liftHRow,slice,liftRow,u.apply_symm_apply,Equiv.refl_apply,
    Equiv.refl_symm]
  split
  · rfl
  · exact congrFun hT _


end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Filter Topology Finset TBlock
open scoped Classical
noncomputable section

variable {I J U V W : Type} {σ ρ : ℝ} {d e l n : ℕ} {D : Polynomial K}

variable {h : J} {A : Finset J}

lemma tag_erase {tag : Fin (n+1) → J} (ht : Function.Injective tag)
    (hne : ∀ i, tag i ≠ h)
    (hA : ∀ j, j ∈ A ↔ j = h ∨ ∃ i, tag i = j) (j : J) :
    j ∈ A.erase (tag (Fin.last n)) ↔ j = h ∨ ∃ i : Fin n, tag i.castSucc = j := by
  rw [mem_erase,hA]
  constructor
  · rintro ⟨hj,hj' | ⟨i,rfl⟩⟩
    · exact Or.inl hj'
    induction i using Fin.lastCases with
    | last => exact (hj rfl).elim
    | cast i => exact Or.inr ⟨i,rfl⟩
  · rintro (rfl | ⟨i,rfl⟩)
    · exact ⟨(hne _).symm,Or.inl rfl⟩
    · exact ⟨fun h => Fin.castSucc_ne_last i (ht h),Or.inr ⟨_,rfl⟩⟩

lemma rowLift_slice_op (e : ℕ) (D : Polynomial K) (a : Primary D.natDegree)
    (hl : 0 < l) (hρ : 0 < ρ) (n : ℕ) (i : Fin n) {b : W → ℝ} (hb : ∀ j, 0 < b j) :
    let w := fun v : Rows e D n × W => rowWt e D n ρ v.1 * b v.2
    Op (radial w ρ) (radial w ρ) (ρ^(D.natDegree*l))
      (liftHRow (slice (Equiv.refl _) (rowMain e D a l n i))) :=
  ((rowMain_op e D a hl hρ n i).slice (Equiv.refl _) hb (fun _ => rfl)).liftHRow hρ

theorem Plan.rows_chart (e : ℕ) (D : Polynomial K) (a : Primary D.natDegree)
    (hl : 0 < l) (hρ : 0 < ρ) (n : ℕ) {V W : Type} [Fintype W]
    (u : V ≃ Rows e D n × W) {w : V → ℝ} {b : W → ℝ} (hb : ∀ j, 0 < b j)
    (hw : ∀ v, w v = rowWt e D n ρ (u v).1 * b (u v).2)
    {tag : Fin n → J} (ht : Function.Injective tag) (hne : ∀ i, tag i ≠ h)
    (hA : ∀ j, j ∈ A ↔ j = h ∨ ∃ i, tag i = j)
    {L : J → ROp V} (hL : ∀ i, L (tag i) = liftHRow (slice u (rowMain e D a l n i))) :
    Plan h ρ (ρ^(D.natDegree*l)) A w L := by
  induction n generalizing V W A with
  | zero =>
    have hA' : A = {h} := by
      ext j
      simp [hA]
    rw [hA']
    let _ : Fintype (Rows e D 0) := inferInstanceAs (Fintype Unit)
    let _ : Fintype V := Fintype.ofEquiv _ u.symm
    exact Plan.done _ _
  | succ n ih =>
    let t := tag (Fin.last n)
    let tag' : Fin n → J := fun i => tag i.castSucc
    have ht' : Function.Injective tag' := ht.comp (Fin.castSucc_injective _)
    have hne' : ∀ i, tag' i ≠ h := fun _ => hne _
    have hi : t ∈ A.erase h :=
      mem_erase.mpr ⟨hne _, (hA t).mpr (Or.inr ⟨_,rfl⟩)⟩
    have hA' : ∀ j, j ∈ A.erase t ↔ j = h ∨ ∃ i, tag' i = j := tag_erase ht hne hA
    let W' := Side W e D.natDegree l
    let U := Rows e D n × W'
    let b' : W' → ℝ := sideWt b ρ
    have hb' : ∀ j, 0 < b' j := sideWt_pos hb hρ
    let w' : U → ℝ := fun v => rowWt e D n ρ v.1 * b' v.2
    have hp : ∀ i, 0 < rowWt e D n ρ i := fun _ => pow_pos hρ _
    have hw' : ∀ v, 0 < w' v := fun _ => mul_pos (hp _) (hb' _)
    let T (i : Fin n) : ROp U := liftHRow (slice (Equiv.refl _) (rowMain e D a l n i))
    let M : J → ROp U := Function.extend tag' T (fun _ => 0)
    have hm (i : Fin n) : M (tag' i) = T i := ht'.extend_apply _ _ _
    have hn : Plan h ρ (ρ^(D.natDegree*l)) (A.erase t) w' M :=
      ih (Equiv.refl _) hb' (fun _ => rfl) ht' hne' hA' hm
    have hd (j : J) (hj : j ∈ (A.erase t).erase h) : ∃ i, tag' i = j :=
      ((hA' j).mp (mem_of_mem_erase hj)).resolve_left (mem_erase.mp hj).1
    have hw0 (v : V) :
        w v = wt (fun p : Rows e D n × Fin (e-1) => rowWt e D n ρ p.1) ρ D.natDegree
          (u v).1 * b (u v).2 := by rw [hw,rowWt_step]
    obtain ⟨κ,P,hs⟩ := chart_split (D := D) (e := e) u a hl hp hb hρ hw0
    have ht0 : L t = liftHRow (slice u (TBlock.main a l)) := by
      rw [show t = tag (Fin.last n) from rfl,hL,rowMain_last]
    refine Plan.step t hi hw' κ (rowIncl u l) P ?_ (fun x _ => rowIncl_shift _ _ x)
      (fun x _ => rowIncl_euler _ _ x) ?_ ?_ hn
    · rw [ht0]
      exact hs
    · intro j hj
      obtain ⟨i,rfl⟩ := hd j hj
      rw [hm]
      exact rowLift_slice_op e D a hl hρ n i hb'
    · intro j hj x _
      obtain ⟨i,rfl⟩ := hd j hj
      rw [hm,show tag' i = tag i.castSucc from rfl,hL,rowMain_cast]
      exact rowIncl_old u l _ (rowMain_op e D a hl hρ n i).zero x

theorem Plan.rows (e : ℕ) (D : Polynomial K) (a : Primary D.natDegree)
    (hl : 0 < l) (hρ : 0 < ρ)
    {tag : Fin n → J} (ht : Function.Injective tag) (hne : ∀ i, tag i ≠ h)
    (hA : ∀ j, j ∈ A ↔ j = h ∨ ∃ i, tag i = j) {L : J → ROp (Rows e D n)}
    (hL : ∀ i, L (tag i) = liftHRow (rowMain e D a l n i)) :
    Plan h ρ (ρ^(D.natDegree*l)) A (rowWt e D n ρ) L := by
  let u := (Equiv.prodPUnit (Rows e D n)).symm
  apply Plan.rows_chart e D a hl hρ n u (b := fun _ => 1) (fun _ => zero_lt_one)
    (fun _ => (mul_one _).symm) ht hne hA
  intro i
  exact hL i


end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open FullMoment.Forms TgfqtLongProof.EvalSum Dwork
open scoped Classical
noncomputable section

theorem choose_speed (B C d : ℕ) (hd : 0 < d) :
    ∃ (M l : ℕ) (ρ q : ℝ), 1 < ρ ∧ ρ < q ∧ 0 < M ∧ M+1 = d*l ∧ 3 ∣ M+1 ∧
      q^(M+B) ≤ Action.maxDist 3 ∧ ‖dworkGamma 3‖⁻¹ * ρ^C < ρ^(M+1) ∧ q^C ≤ 2 := by
  let l := 3 * (10 * (B+C+1))
  let M := d*l - 1
  have hlo : 0 < l := by unfold l;omega
  have hle : l ≤ d*l := Nat.le_mul_of_pos_left _ hd
  have hM : M+1 = d*l := Nat.sub_add_cancel (by omega)
  have hm : 30 * (B+C+1) ≤ M+1 := by rw [hM];unfold l at *;omega
  have hmr : 30 * ((B:ℝ)+C+1) ≤ (M:ℝ)+1 := by exact_mod_cast hm
  have ht : 3 ∣ M+1 := by rw [hM];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  let L := 20*((M:ℝ)+1)
  have hL : 0 < L := by unfold L;positivity
  let ρ := (3:ℝ)^(11/L)
  let q := (3:ℝ)^(12/L)
  have h3 : (1:ℝ) < 3 := by norm_num
  have h0 : (0:ℝ) < 3 := by norm_num
  have hr : 1 < ρ := Real.one_lt_rpow h3 (by positivity)
  have hq : ρ < q := Real.rpow_lt_rpow_of_exponent_lt h3 (div_lt_div_of_pos_right (by norm_num) hL)
  refine ⟨M,l,ρ,q,hr,hq,by omega,hM,ht,?_,?_,?_⟩
  · unfold q Action.maxDist
    rw [← Real.rpow_mul_natCast h0.le]
    push_cast
    apply Real.rpow_le_rpow_of_exponent_le h3.le
    rw [div_mul_eq_mul_div,div_le_iff₀ hL]
    unfold L
    linarith
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,inv_pow,gamma_norm_three,inv_inv,← pow_mul,← pow_mul]
    unfold ρ
    rw [← Real.rpow_mul_natCast h0.le,← Real.rpow_mul_natCast h0.le]
    conv_lhs => lhs;rw [← Real.rpow_one (3:ℝ)]
    rw [← Real.rpow_add h0]
    apply Real.rpow_lt_rpow_of_exponent_lt h3
    push_cast
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← lt_sub_iff_add_lt,div_sub_div_same,lt_div_iff₀ hL]
    unfold L
    linarith
  · have hq' : (q^C)^2 ≤ 3 := by
      unfold q
      rw [← pow_mul,← Real.rpow_mul_natCast h0.le]
      conv_rhs => rw [← Real.rpow_one (3:ℝ)]
      apply Real.rpow_le_rpow_of_exponent_le h3.le
      rw [div_mul_eq_mul_div,div_le_iff₀ hL]
      push_cast
      unfold L
      linarith
    nlinarith


end
end FullMoment.Affine.HVar
