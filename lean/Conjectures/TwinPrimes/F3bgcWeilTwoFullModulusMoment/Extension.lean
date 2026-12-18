import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Reduction
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.BandOp
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Perturb

namespace FullMoment.Forms.Koszul
open Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {A : Finset I} {i : I}
    {D : I → Module.End K V} {E : I → Module.End K W} {e : Order I} {d : ℕ}
    {p : V →ₗ[K] W}

structure Extension (A : Finset I) (i : I) (D : I → Module.End K V) (E : I → Module.End K W)
    (p : V →ₗ[K] W) : Prop where
  mem : i ∈ A
  inj : Function.Injective p
  commute : ∀ j ∈ A, ∀ x, E j (p x) = p (D j x)
  lift : ∀ y, ∃ u, y - E i u ∈ LinearMap.range p
  cancel : ∀ y, E i y ∈ LinearMap.range p → y ∈ LinearMap.range p

namespace Extension
variable (h : Extension A i D E p)
include h

lemma delta_map (e : Order I) (x : Sheet I V) {s : Finset I} (hs : s ⊆ A) :
    delta e E (p ∘ x) s = p (delta e D x s) := by
  rw [delta_apply,delta_apply,map_sum]
  exact sum_congr rfl fun j hj => by rw [Function.comp_apply,h.commute j (hs hj),map_smul]

lemma closed {x : Sheet I V} (hx : Closed e A D d x) : Closed e A E d (p ∘ x) :=
  fun s hs hd => by rw [h.delta_map _ _ hs,hx s hs hd,map_zero]

lemma forward {x : Sheet I V} (hx : Boundary e A D d x) : Boundary e A E d (p ∘ x) := by
  obtain ⟨y,hy⟩ := hx
  exact ⟨p ∘ y,fun s hs hd => by rw [h.delta_map _ _ hs,hy s hs hd]; rfl⟩

omit [Fintype I] in
lemma preserve {j : I} (hj : j ∈ A) {y : W} (hy : y ∈ LinearMap.range p) :
    E j y ∈ LinearMap.range p := by
  obtain ⟨x,rfl⟩ := hy
  exact ⟨D j x,(h.commute j hj x).symm⟩

lemma adjust (e : Order I) (y : Sheet I W) :
    ∃ v : Sheet I W, ∀ s, i ∈ s → (y - delta e E v) s ∈ LinearMap.range p := by
  choose u hu using h.lift
  let v : Sheet I W := fun s =>
    if i ∈ s then 0 else sign e s i • u (y (insert i s))
  refine ⟨v,fun s hs => ?_⟩
  have ht : i ∉ s.erase i := notMem_erase _ _
  have hz : delta e E v (insert i (s.erase i)) = E i (u (y s)) := by
    rw [delta_apply,sum_insert ht,erase_insert ht,sum_eq_zero,add_zero]
    · dsimp only [v]
      rw [ite_eq_right ht,map_smul,smul_smul,sign_sq,one_smul,insert_erase hs]
    · intro j hj
      have hi : i ∈ (insert i (s.erase i)).erase j :=
        mem_erase.mpr ⟨(ne_of_mem_of_not_mem hj ht).symm,mem_insert_self ..⟩
      have he : v ((insert i (s.erase i)).erase j) = 0 := ite_eq_left hi
      rw [he,map_zero,smul_zero]
  rw [insert_erase hs] at hz
  rw [Pi.sub_apply,hz]
  exact hu _

lemma propagate {z : Sheet I W} (hz : ∀ s, i ∈ s → z s ∈ LinearMap.range p)
    (hy : ∀ s ⊆ A, s.card = d → delta e E z s ∈ LinearMap.range p) :
    ∀ s ⊆ A, s.card+1 = d → z s ∈ LinearMap.range p := by
  intro s hs hd
  by_cases hi : i ∈ s
  · exact hz s hi
  have ht := hy (insert i s) (insert_subset h.mem hs) (by rw [card_insert_of_notMem hi,hd])
  rw [delta_apply,sum_insert hi,erase_insert hi] at ht
  have hc : (∑ j ∈ s, sign e ((insert i s).erase j) j • E j (z ((insert i s).erase j))) ∈
      LinearMap.range p := by
    refine (LinearMap.range p).sum_mem fun j hj => (LinearMap.range p).smul_mem _
      (h.preserve (hs hj) (hz _ ?_))
    exact mem_erase.mpr ⟨(ne_of_mem_of_not_mem hj hi).symm,mem_insert_self ..⟩
  have hr := (LinearMap.range p).smul_mem (sign e s i) ((LinearMap.range p).sub_mem ht hc)
  rw [add_sub_cancel_right,smul_smul,sign_sq,one_smul] at hr
  exact h.cancel _ hr

lemma reflect (hf : Flat e A E) {x : Sheet I V} (hx : Boundary e A E d (p ∘ x)) :
    Boundary e A D d x := by
  obtain ⟨y,hy⟩ := hx
  obtain ⟨v,hv⟩ := h.adjust e y
  let z := y - delta e E v
  have he : ∀ s ⊆ A, s.card = d → delta e E z s = p (x s) := by
    intro s hs hd
    unfold z
    rw [map_sub,Pi.sub_apply,hf v s hs,sub_zero,hy s hs hd]
    rfl
  have hm := h.propagate (d := d) (e := e) hv (fun s hs hd => ⟨_,(he s hs hd).symm⟩)
  let g : Sheet I V := fun s => Function.invFun p (z s)
  refine ⟨g,fun s hs hd => h.inj ?_⟩
  rw [← h.delta_map e g hs,← he s hs hd]
  refine delta_congr e E fun j hj => Function.invFun_eq (hm _ ((erase_subset j s).trans hs) ?_)
  rw [card_erase_of_mem hj,← hd]
  have := card_pos.mpr ⟨j,hj⟩
  omega

def toCycle (h : Extension A i D E p) (e : Order I) (d : ℕ) :
    cyc e A D d →ₗ[K] cyc e A E d where
  toFun x := ⟨p ∘ x.val,h.closed x.property⟩
  map_add' x y := Subtype.ext (funext fun s => map_add p (x.val s) (y.val s))
  map_smul' a x := Subtype.ext (funext fun s => map_smul p a (x.val s))

def toH (h : Extension A i D E p) (e : Order I) (d : ℕ) :
    H e A D d →ₗ[K] H e A E d :=
  Submodule.liftQ _ ((mkH e A E d).comp (h.toCycle e d))
    (fun _ hx => LinearMap.mem_ker.mpr ((mkH_zero _).mpr (h.forward hx)))

theorem injective (hf : Flat e A E) (d : ℕ) : Function.Injective (h.toH e d) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨y,rfl⟩ := mkH_surj x
  change mkH e A E d (h.toCycle e d y) = 0 at hx
  exact (mkH_zero _).mpr (h.reflect hf ((mkH_zero _).mp hx))

end Extension

end
end FullMoment.Forms.Koszul

namespace FullMoment.Affine.HVar
open Filter Topology Dwork Finset
open scoped Classical
noncomputable section

variable {I : Type} {d : I → ℕ} {P : (I → K) → I → K} {f g : Line I} {π : K}

def negShift (P : (I → K) → I → K) (f : Line I) : Line I :=
  fun z => P (fun i => f (i,z.2+1)) z.1

def negWeight (d : I → ℕ) (k : ℕ) (R : ℝ) (z : I × ℕ) : ℝ := R^(d z.1 + (k+1)*z.2)

lemma negWeight_pos {R : ℝ} (hR : 1 < R) (d : I → ℕ) (k : ℕ) (z : I × ℕ) :
    0 < negWeight d k R z := pow_pos (by linarith : 0 < R) _

lemma negWeight_dom (hf : OC (lineDeg d) f) (k : ℕ) :
    ∃ R : ℝ, 1 < R ∧ Dom (negWeight d k R) f := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  have ht : Tendsto (fun r : ℝ => ρ*r^(k+1)) (𝓝[>] 1) (𝓝 (ρ*1^(k+1))) :=
    (tendsto_const_nhds.mul (tendsto_id.pow (k+1))).mono_left nhdsWithin_le_nhds
  obtain ⟨R,hR,hR'⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r from self_mem_nhdsWithin) |>.and
    (ht.eventually (gt_mem_nhds (by simpa using hρ1 : ρ*1^(k+1) < 1)))).exists
  change 1 < R at hR
  refine ⟨R,hR,C,hC,fun z => ?_⟩
  have hr := negWeight_pos hR d k z
  refine (mul_le_mul_of_nonneg_right (hf z) hr.le).trans ?_
  rw [mul_assoc]
  apply mul_le_of_le_one_right hC
  have he : d z.1+(k+1)*z.2 ≤ (k+1)*lineDeg d z := by
    rw [lineDeg,Nat.mul_add]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR.le he) (pow_nonneg hρ.le _)).trans ?_
  rw [pow_mul,← mul_pow]
  have : 0 < R := by linarith
  exact pow_le_one₀ (by positivity) hR'.le

lemma negWeight_oc {R : ℝ} {k : ℕ} (hR : 1 < R) (hf : Dom (negWeight d k R) f) :
    OC (lineDeg d) f := by
  obtain ⟨C,hC,hf⟩ := hf
  have hr : 0 < R := by linarith
  refine ⟨R⁻¹,C,by positivity,inv_lt_one_of_one_lt₀ hR,hC,fun z => ?_⟩
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (hf z)
  exact pow_le_pow_right₀ hR.le (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)) _)

lemma negShift_op (h : BandOp d P) :
    ∃ k : ℕ, ∀ R : ℝ, 1 < R →
      Op (negWeight d k R) (negWeight d k R) R⁻¹ (negShift P) := by
  obtain ⟨k,hk⟩ := h.band
  refine ⟨k,fun R hR => ?_⟩
  have hr : 0 < R := by linarith
  refine ⟨by positivity,?_,?_,?_⟩
  · intro x y _ _
    exact funext fun z => congrFun (h.add (fun i => x (i,z.2+1)) (fun i => y (i,z.2+1))) z.1
  · intro a x _
    exact funext fun z => congrFun (h.smul a (fun i => x (i,z.2+1))) z.1
  · intro A x hA hx z
    have hw := negWeight_pos hR d k z
    rw [← le_div_iff₀ hw]
    refine hk _ _ _ (by positivity) (fun j hj _ => ?_)
    rw [le_div_iff₀ hw,inv_mul_eq_div,le_div_iff₀ hr,mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (hx (j,z.2+1))
    unfold negWeight
    rw [← pow_succ]
    apply pow_le_pow_right₀ hR.le
    simp only [Nat.mul_succ]
    omega


end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Filter Topology Dwork Finset
open scoped Classical
noncomputable section

variable {I : Type} {d : I → ℕ} {P : (I → K) → I → K} {f g : Line I} {π : K}

lemma negShift_solve (h : BandOp d P) (hf : OC (lineDeg d) f) :
    ∃ g, OC (lineDeg d) g ∧ g - negShift P g = f := by
  obtain ⟨k,hk⟩ := negShift_op h
  obtain ⟨R,hR,hd⟩ := negWeight_dom hf k
  have ht := hk R hR
  have hp := negWeight_pos hR d k
  have hi := inv_lt_one_of_one_lt₀ hR
  exact ⟨_,negWeight_oc hR (ht.neumann_dom hp hi hd),
    sub_eq_iff_eq_add.mpr (ht.neumann_fix hp hi hd)⟩

lemma negShift_inj (h : BandOp d P) (hf : OC (lineDeg d) f) (he : f - negShift P f = 0) :
    f = 0 := by
  obtain ⟨k,hk⟩ := negShift_op h
  obtain ⟨R,hR,hd⟩ := negWeight_dom hf k
  have ht := hk R hR
  have hp := negWeight_pos hR d k
  have hi := inv_lt_one_of_one_lt₀ hR
  have huz := ht.neumann_unique hp hi (Dom.zero _) (Dom.zero _) (by rw [ht.zero,add_zero])
  have huf := ht.neumann_unique hp hi (Dom.zero _) hd (by rw [zero_add]; exact sub_eq_zero.mp he)
  exact huf.symm.trans huz

def negEuler (π : K) (P : (I → K) → I → K) (f : Line I) : Line I :=
  fun z => -((z.2+1 : ℕ):K)*f z + π * negShift P f z

def negScalar (π : K) (n : ℕ) : K := -π⁻¹ * expCoeff (-π) (n+1)

lemma negScalar_reg (hπ : ‖π‖^2 = (3:ℝ)⁻¹) : Regular (negScalar π) :=
  (exp_regular (π := -π) (by rw [norm_neg,hπ])).shift (neg_ne_zero.mpr
    (inv_ne_zero (pi_ne hπ))) 1

lemma negEuler_change (h : BandOp d P) (hπ : ‖π‖^2 = (3:ℝ)⁻¹) (f : Line I) :
    Scale Prod.snd (negScalar π) (negEuler π P f) =
      Scale Prod.snd (expCoeff (-π)) f - negShift P (Scale Prod.snd (expCoeff (-π)) f) := by
  funext z
  have ht : negShift P (Scale Prod.snd (expCoeff (-π)) f) z =
      expCoeff (-π) (z.2+1) * negShift P f z :=
    congrFun (h.smul (expCoeff (-π) (z.2+1)) (fun i => f (i,z.2+1))) z.1
  rw [Pi.sub_apply,ht,Scale,Scale,negEuler,negScalar,expCoeff_succ,neg_neg]
  have h₁ := pi_ne hπ
  have h₂ : ((z.2+1 : ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp
  ring

lemma negEuler_solve (h : BandOp d P) (hπ : ‖π‖^2 = (3:ℝ)⁻¹) (hf : OC (lineDeg d) f) :
    ∃ g, OC (lineDeg d) g ∧ negEuler π P g = f := by
  have hr := negScalar_reg hπ
  have he : ∀ z : I × ℕ, z.2 ≤ lineDeg d z := fun z => Nat.le_add_left _ _
  have hg := exp_regular (π := -π) (by rw [norm_neg,hπ])
  obtain ⟨y,hy,hy'⟩ := negShift_solve h (hf.scale hr.bound he)
  obtain ⟨g,hg,hgy⟩ := hg.exists_scale he hy
  exact ⟨g,hg,hr.scale_inj (e := Prod.snd) (by rw [negEuler_change h hπ,hgy,hy'])⟩

lemma negEuler_inj (h : BandOp d P) (hπ : ‖π‖^2 = (3:ℝ)⁻¹)
    (hf : OC (lineDeg d) f) (heq : negEuler π P f = 0) : f = 0 := by
  have he : ∀ z : I × ℕ, z.2 ≤ lineDeg d z := fun z => Nat.le_add_left _ _
  have hg := exp_regular (π := -π) (by rw [norm_neg,hπ])
  apply hg.scale_inj (e := Prod.snd)
  have hz (c : ℕ → K) : Scale Prod.snd c (0 : Line I) = 0 := funext fun _ => mul_zero _
  rw [hz]
  apply negShift_inj h (hf.scale hg.bound he)
  rw [← negEuler_change h hπ,heq,hz]


end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Filter Topology Dwork Finset
open scoped Classical
noncomputable section

variable {I : Type} {d : I → ℕ} {P : (I → K) → I → K} {f g : Line I} {π : K}

def posH (f : Line I) : Laurent I := fun z =>
  if z.2 < 0 then 0 else f (z.1,z.2.toNat)

def negH (x : Laurent I) : Line I := fun z => x (z.1,-((z.2+1 : ℕ):ℤ))

def negExtend (f : Line I) : Laurent I := fun z =>
  if z.2 < 0 then f (z.1,(-z.2-1).toNat) else 0

def eulerH (π : K) (P : (I → K) → I → K) (x : Laurent I) : Laurent I :=
  fun z => (z.2:K)*x z + π * P (fun i => x (i,z.2-1)) z.1

def positiveEuler (π : K) (P : (I → K) → I → K) (f : Line I) : Line I :=
  fun z => (z.2:K)*f z + if z.2 = 0 then 0 else π * P (fun i => f (i,z.2-1)) z.1

variable {x : Laurent I}

lemma posH_oc (hf : OC (lineDeg d) f) : OC (laurentDeg d) (posH f) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  refine ⟨ρ,C,hρ,hρ1,hC,fun z => ?_⟩
  rw [posH]
  split
  · rw [norm_zero]; positivity
  · refine (hf _).trans_eq ?_
    rw [lineDeg,laurentDeg,show z.2.toNat = z.2.natAbs by omega]

lemma negH_oc (hx : OC (laurentDeg d) x) : OC (lineDeg d) (negH x) :=
  hx.select (e := lineDeg d) (fun z => (z.1,-((z.2+1 : ℕ):ℤ))) 0
    (by intro z; simp only [lineDeg,laurentDeg];omega)

lemma negExtend_oc (hf : OC (lineDeg d) f) : OC (laurentDeg d) (negExtend f) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  refine ⟨ρ,C/ρ,hρ,hρ1,by positivity,fun z => ?_⟩
  rw [negExtend]
  split
  · refine (hf _).trans_eq ?_
    rw [div_mul_eq_mul_div,eq_div_iff hρ.ne',mul_assoc,← pow_succ,
      show lineDeg d (z.1,(-z.2-1).toNat) + 1 = laurentDeg d z by
        simp only [lineDeg,laurentDeg]; omega]
  · rw [norm_zero]; positivity

lemma negH_pos (f : Line I) : negH (posH f) = 0 := by
  funext z
  rw [negH,posH,ite_eq_left (by dsimp; omega)]
  rfl

lemma negH_neg (f : Line I) : negH (negExtend f) = f := by
  funext z
  rw [negH,negExtend,ite_eq_left (by dsimp; omega)]
  simp

lemma posH_inj : Function.Injective (posH (I := I)) := by
  intro f g h
  funext z
  simpa [posH,show ¬ (z.2:ℤ) < 0 by omega] using congrFun h (z.1,(z.2:ℤ))

lemma negH_kernel (hx : OC (laurentDeg d) x) (hn : negH x = 0) :
    ∃ f, OC (lineDeg d) f ∧ posH f = x := by
  refine ⟨_,hx.select (e := lineDeg d) (fun z => (z.1,(z.2:ℤ))) 0
    (by intro z; simp [lineDeg,laurentDeg]),?_⟩
  funext z
  rw [posH]
  split
  · rename_i h
    have he := congrFun hn (z.1,(-z.2-1).toNat)
    simp only [negH,Pi.zero_apply] at he
    rw [show -(((-z.2-1).toNat+1 : ℕ):ℤ) = z.2 by omega] at he
    exact he.symm
  · rw [Int.toNat_of_nonneg (by omega)]

lemma posH_add (f g : Line I) : posH (f+g) = posH f + posH g := by
  funext z
  simp only [posH,Pi.add_apply]
  split <;> simp

lemma posH_smul (a : K) (f : Line I) : posH (a • f) = a • posH f := by
  funext z
  simp only [posH,Pi.smul_apply]
  split <;> simp

lemma band_zero (h : BandOp d P) : P 0 = 0 := by
  simpa only [zero_smul] using h.smul 0 0

lemma eulerH_pos (h : BandOp d P) (π : K) (f : Line I) :
    eulerH π P (posH f) = posH (positiveEuler π P f) := by
  funext z
  by_cases hn : z.2 < 0
  · simp [posH,eulerH,hn,show z.2-1 < 0 by omega,show P (fun _ => 0) = 0 from band_zero h]
  by_cases hz : z.2 = 0
  · simp [posH,eulerH,positiveEuler,hz,show P (fun _ => 0) = 0 from band_zero h]
  simp only [posH,eulerH,positiveEuler,ite_eq_right hn,ite_eq_right (show ¬ z.2-1 < 0 by omega),
    ite_eq_right (show z.2.toNat ≠ 0 by omega),show (z.2-1).toNat = z.2.toNat-1 by omega]
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]


end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Filter Topology Dwork Finset
open scoped Classical
noncomputable section

variable {I : Type} {d : I → ℕ} {P : (I → K) → I → K} {f g : Line I} {π : K}

open FullMoment.Forms.Koszul

lemma eulerH_neg (π : K) (P : (I → K) → I → K) (x : Laurent I) :
    negH (eulerH π P x) = negEuler π P (negH x) := by
  funext z
  simp only [negH,eulerH,negEuler,negShift,Int.cast_neg,Int.cast_natCast]
  rw [show -((z.2+1 : ℕ):ℤ)-1 = -((z.2+1+1 : ℕ):ℤ) by omega]

def posMap (d : I → ℕ) : oc (lineDeg d) →ₗ[K] oc (laurentDeg d) where
  toFun x := ⟨posH x.val,posH_oc x.property⟩
  map_add' x y := Subtype.ext (posH_add x.val y.val)
  map_smul' a x := Subtype.ext (posH_smul a x.val)

lemma posMap_range (y : oc (laurentDeg d)) :
    y ∈ LinearMap.range (posMap d) ↔ negH y.val = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact negH_pos x.val
  · intro h
    obtain ⟨f,hf,he⟩ := negH_kernel y.property h
    exact ⟨⟨f,hf⟩,Subtype.ext he⟩

variable {J : Type} {A : Finset J} {i : J}
    {D : J → Module.End K (oc (lineDeg d))} {E : J → Module.End K (oc (laurentDeg d))}

theorem pos_extension (h : BandOp d P) (hπ : ‖π‖^2 = (3:ℝ)⁻¹) (hi : i ∈ A)
    (hiD : ∀ x, (D i x).val = positiveEuler π P x.val)
    (hiE : ∀ y, (E i y).val = eulerH π P y.val)
    (ht : ∀ j ∈ A.erase i, ∀ x, (E j (posMap d x)).val = posH (D j x).val) :
    Extension A i D E (posMap d) := by
  refine ⟨hi,fun _ _ he => Subtype.ext (posH_inj (congrArg Subtype.val he)),?_,?_,?_⟩
  · intro j hj x
    by_cases hji : j = i
    · subst j
      apply Subtype.ext
      rw [hiE]
      change eulerH π P (posH x.val) = posH (D i x).val
      rw [hiD,eulerH_pos h]
    · exact Subtype.ext (ht j (mem_erase.mpr ⟨hji,hj⟩) x)
  · intro y
    obtain ⟨g,hg,he⟩ := negEuler_solve h hπ (negH_oc y.property)
    let z : oc (laurentDeg d) := ⟨negExtend g,negExtend_oc hg⟩
    refine ⟨z,(posMap_range _).mpr ?_⟩
    change negH y.val - negH (E i z).val = 0
    rw [hiE,eulerH_neg,show z.val = negExtend g from rfl,negH_neg,he,sub_self]
  · intro y hy
    rw [posMap_range,hiE,eulerH_neg] at hy
    exact (posMap_range y).mpr (negEuler_inj h hπ (negH_oc y.property) hy)


end
end FullMoment.Affine.HVar
