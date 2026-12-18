import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Perturb
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.BandOp

namespace FullMoment.Affine.HVar.TBlock
open Filter Topology Finset
open scoped Classical
noncomputable section

abbrev Coord (I : Type) (d : ℕ) := (I × Fin d) × ℤ
abbrev LowZ (d l : ℕ) := ↥(Finset.Ico (-((d*l : ℕ) : ℤ)) (l : ℤ))
abbrev Low (I : Type) (d l : ℕ) := (I × Fin d) × LowZ d l

variable {I : Type} {d l : ℕ} {b : I → ℝ} {ρ C : ℝ} {f g : Coord I d → K}

def deg (r : Fin d) (z : ℤ) : ℕ :=
  if 0 ≤ z then r.val + d * z.toNat else z.natAbs

def wt (b : I → ℝ) (ρ : ℝ) (d : ℕ) (u : Coord I d) : ℝ :=
  b u.1.1 * ρ^deg u.1.2 u.2

def lowWt (b : I → ℝ) (ρ : ℝ) (d l : ℕ) (u : Low I d l) : ℝ :=
  wt b ρ d (u.1,u.2.val)

structure Primary (d : ℕ) where
  c : K
  norm : ‖c‖ = 1
  A : (Fin d → K) ≃ₗ[K] (Fin d → K)
  unit : ∀ {x : Fin d → K} {L : ℝ}, (∀ r, ‖x r‖ ≤ L) → ∀ r, ‖A x r‖ ≤ L
  inv : ∀ {x : Fin d → K} {L : ℝ}, (∀ r, ‖x r‖ ≤ L) → ∀ r, ‖A.symm x r‖ ≤ L

def stripe (f : Coord I d → K) (i : I) (z : ℤ) (r : Fin d) : K := f ((i,r),z)

def constStripe (f : Coord I d → K) (i : I) (r : Fin d) : K :=
  if r.val = 0 then f ((i,r),0) else 0

def main (a : Primary d) (l : ℕ) (f : Coord I d → K) (u : Coord I d) : K :=
  if (l:ℤ) ≤ u.2 then a.c * f (u.1,u.2-l)
  else if u.2 < -((d*l:ℕ):ℤ) then a.A (stripe f u.1.1 (u.2 + (d*l:ℕ))) u.1.2
  else if u.2 = -((d*l:ℕ):ℤ) then a.A (constStripe f u.1.1) u.1.2 else 0

def back (a : Primary d) (l : ℕ) (f : Coord I d → K) (u : Coord I d) : K :=
  if 0 ≤ u.2 then a.c⁻¹ * f (u.1,u.2+l)
  else a.A.symm (stripe f u.1.1 (u.2 - (d*l:ℕ))) u.1.2

def incl (d l : ℕ) (f : Low I d l → K) (u : Coord I d) : K :=
  if h : u.2 ∈ Finset.Ico (-((d*l:ℕ):ℤ)) (l:ℤ) then f (u.1,⟨u.2,h⟩) else 0

def trim (d l : ℕ) (f : Coord I d → K) (u : Low I d l) : K := f (u.1,u.2.val)

def proj (a : Primary d) (l : ℕ) (f : Coord I d → K) : Low I d l → K :=
  trim d l (f - main a l (back a l f))

lemma wt_pos (hb : ∀ i, 0 < b i) (hρ : 0 < ρ) (u : Coord I d) : 0 < wt b ρ d u :=
  mul_pos (hb _) (pow_pos hρ _)

lemma lowWt_pos (hb : ∀ i, 0 < b i) (hρ : 0 < ρ) (u : Low I d l) : 0 < lowWt b ρ d l u :=
  wt_pos hb hρ _

lemma deg_step (r : Fin d) {z : ℤ} (hz : 0 ≤ z) (l : ℕ) :
    deg r (z+l) = deg r z + d*l := by
  rw [deg,deg,ite_eq_left (show 0 ≤ z + (l:ℤ) by omega),ite_eq_left hz,
    Int.toNat_add hz (by omega),Int.toNat_natCast,Nat.mul_add,add_assoc]

lemma deg_back (r s : Fin d) {z : ℤ} (hz : z < 0) (n : ℕ) :
    deg r (z-n) = deg s z + n := by
  rw [deg,deg,ite_eq_right (show ¬ 0 ≤ z - (n:ℤ) by omega),ite_eq_right (not_le.mpr hz)]
  omega

lemma deg_const (r : Fin d) (n : ℕ) (hn : 0 < n) :
    deg r (-(n:ℤ)) = n := by
  rw [deg,ite_eq_right (by omega)]
  omega

lemma stripe_add (f g : Coord I d → K) (i : I) (z : ℤ) :
    stripe (f+g) i z = stripe f i z + stripe g i z := rfl

lemma stripe_smul (c : K) (f : Coord I d → K) (i : I) (z : ℤ) :
    stripe (c • f) i z = c • stripe f i z := rfl

lemma constStripe_add (f g : Coord I d → K) (i : I) :
    constStripe (f+g) i = constStripe f i + constStripe g i := by
  ext r
  by_cases hr : r.val = 0 <;> simp [constStripe,hr]

lemma constStripe_smul (c : K) (f : Coord I d → K) (i : I) :
    constStripe (c • f) i = c • constStripe f i := by
  ext r
  by_cases hr : r.val = 0 <;> simp [constStripe,hr]

lemma main_size (a : Primary d) (hl : 0 < l) (hb : ∀ i, 0 < b i) (hρ : 0 < ρ)
    (hC : 0 ≤ C) (hf : Size (wt b ρ d) f C) :
    Size (wt b ρ d) (main a l f) (ρ^(d*l)*C) := by
  rintro ⟨⟨i,r⟩,z⟩
  change ‖main a l f ((i,r),z)‖ * (b i * ρ^deg r z) ≤ _
  have hn := Nat.mul_pos (show 0 < d from lt_of_le_of_lt (Nat.zero_le _) r.isLt) hl
  have hpos : 0 < b i * ρ^deg r z := mul_pos (hb _) (pow_pos hρ _)
  have lift_bound (s : Fin d) (y : ℤ) (hy : deg r z = deg s y + d*l) :
      ‖f ((i,s),y)‖ * (b i * ρ^deg r z) ≤ ρ^(d*l)*C := by
    rw [hy,pow_add,← mul_assoc (b i),← mul_assoc,mul_comm _ (ρ^(d*l))]
    exact mul_le_mul_of_nonneg_left (hf ((i,s),y)) (pow_nonneg hρ.le _)
  simp only [main]
  split
  · rename_i hz
    rw [norm_mul,a.norm,one_mul]
    apply lift_bound
    simpa only [sub_add_cancel] using deg_step r (z := z-l) (by omega) l
  split
  · rename_i hz
    rw [← le_div_iff₀ hpos]
    apply a.unit _ r
    intro s
    rw [le_div_iff₀ hpos]
    apply lift_bound
    simpa only [add_sub_cancel_right] using deg_back r s (z := z+(d*l:ℕ)) (by omega) (d*l)
  split
  · rename_i hz
    rw [← le_div_iff₀ hpos]
    apply a.unit _ r
    intro s
    rw [le_div_iff₀ hpos,constStripe]
    split
    · rename_i hs
      apply lift_bound
      rw [hz,deg_const _ _ hn]
      simp [deg,hs]
    rw [norm_zero,zero_mul]
    positivity
  rw [norm_zero,zero_mul]
  positivity

lemma back_size (a : Primary d) (l : ℕ) (hb : ∀ i, 0 < b i) (hρ : 0 < ρ)
    (hf : Size (wt b ρ d) f C) :
    Size (wt b ρ d) (back a l f) ((ρ^(d*l))⁻¹*C) := by
  rintro ⟨⟨i,r⟩,z⟩
  change ‖back a l f ((i,r),z)‖ * (b i * ρ^deg r z) ≤ _
  have hpos : 0 < b i * ρ^deg r z := mul_pos (hb _) (pow_pos hρ _)
  have lift_bound (s : Fin d) (y : ℤ) (hy : deg s y = deg r z + d*l) :
      ‖f ((i,s),y)‖ * (b i * ρ^deg r z) ≤ (ρ^(d*l))⁻¹*C := by
    rw [← div_eq_inv_mul,le_div_iff₀ (pow_pos hρ _),mul_assoc,mul_assoc,← pow_add,← hy]
    exact hf ((i,s),y)
  simp only [back]
  split
  · rename_i hz
    rw [norm_mul,norm_inv,a.norm,inv_one,one_mul]
    exact lift_bound _ _ (deg_step r hz l)
  · rename_i hz
    rw [← le_div_iff₀ hpos]
    apply a.inv _ r
    intro s
    rw [le_div_iff₀ hpos]
    exact lift_bound s _ (deg_back s r (lt_of_not_ge hz) _)

lemma main_op (a : Primary d) (hl : 0 < l) (hb : ∀ i, 0 < b i) (hρ : 0 < ρ) :
    Op (wt b ρ d) (wt b ρ d) (ρ^(d*l)) (main a l) where
  nonneg := (pow_pos hρ _).le
  add _ _ := by
    funext u
    simp only [main,stripe_add,constStripe_add,map_add,Pi.add_apply,mul_add]
    split_ifs <;> simp
  smul c _ _ := by
    funext u
    simp only [main,stripe_smul,constStripe_smul,map_smul,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> ring
  bound hC hf := main_size a hl hb hρ hC hf

lemma back_op (a : Primary d) (l : ℕ) (hb : ∀ i, 0 < b i) (hρ : 0 < ρ) :
    Op (wt b ρ d) (wt b ρ d) (ρ^(d*l))⁻¹ (back a l) where
  nonneg := (inv_pos.mpr (pow_pos hρ _)).le
  add _ _ := by
    funext u
    simp only [back,stripe_add,map_add,Pi.add_apply,mul_add]
    split_ifs <;> rfl
  smul c _ _ := by
    funext u
    simp only [back,stripe_smul,map_smul,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> ring
  bound _ hf := back_size a l hb hρ hf

lemma incl_op (d l : ℕ) (b : I → ℝ) (ρ : ℝ) :
    Op (lowWt b ρ d l) (wt b ρ d) 1 (incl d l) where
  nonneg := zero_le_one
  add _ _ := by
    funext u
    simp only [incl,Pi.add_apply]
    split <;> simp
  smul c _ _ := by
    funext u
    simp only [incl,Pi.smul_apply]
    split <;> simp
  bound hC hf := by
    rw [one_mul]
    intro u
    rw [incl]
    split
    · rename_i h
      exact hf (u.1,⟨u.2,h⟩)
    rw [norm_zero,zero_mul]
    exact hC

lemma trim_op (d l : ℕ) (b : I → ℝ) (ρ : ℝ) :
    Op (wt b ρ d) (lowWt b ρ d l) 1 (trim d l) where
  nonneg := zero_le_one
  add _ _ := rfl
  smul _ _ _ := rfl
  bound _ hf := by
    rw [one_mul]
    exact fun u => hf (u.1,u.2.val)

lemma proj_op (a : Primary d) (hl : 0 < l) (hb : ∀ i, 0 < b i) (hρ : 0 < ρ) :
    Op (wt b ρ d) (lowWt b ρ d l) 1 (proj a l) := by
  have h := (main_op a hl hb hρ).comp (back_op a l hb hρ)
  rw [mul_inv_cancel₀ (pow_pos hρ _).ne'] at h
  have ht := (trim_op d l b ρ).comp ((Op.id _).minus h (wt_pos hb hρ))
  rw [max_self,mul_one] at ht
  exact ht

lemma stripe_main (a : Primary d) (l : ℕ) (f : Coord I d → K) (i : I) {z : ℤ}
    (hz : z < 0) : stripe (main a l f) i (z - (d*l:ℕ)) = a.A (stripe f i z) := by
  ext r
  simp only [stripe,main]
  rw [ite_eq_right (by omega),ite_eq_left (by omega),sub_add_cancel]

lemma stripe_incl (f : Low I d l → K) (i : I) {z : ℤ} (hz : z < 0) :
    stripe (incl d l f) i (z - (d*l:ℕ)) = 0 := by
  ext r
  simp [stripe,incl,not_le.mpr hz]

lemma stripe_back (a : Primary d) (l : ℕ) (f : Coord I d → K) (i : I) {z : ℤ}
    (hz : z < -((d*l:ℕ):ℤ)) :
    stripe (back a l f) i (z + (d*l:ℕ)) = a.A.symm (stripe f i z) := by
  ext r
  simp only [stripe,back]
  rw [ite_eq_right (by omega),add_sub_cancel_right]

lemma back_main (a : Primary d) (l : ℕ) (f : Coord I d → K) :
    back a l (main a l f) = f := by
  have hc : a.c ≠ 0 := norm_pos_iff.mp (by rw [a.norm];norm_num)
  funext ⟨⟨i,r⟩,z⟩
  simp only [back]
  split
  · rename_i hz
    simp only [main]
    rw [ite_eq_left (by omega),add_sub_cancel_right,inv_mul_cancel_left₀ hc]
  · rename_i hz
    rw [stripe_main a l f i (lt_of_not_ge hz),LinearEquiv.symm_apply_apply]
    rfl

lemma back_incl (a : Primary d) (f : Low I d l → K) :
    back a l (incl d l f) = 0 := by
  funext ⟨⟨i,r⟩,z⟩
  simp only [back]
  split
  · rename_i hz
    simp only [incl]
    rw [dite_eq_right (by rw [mem_Ico];omega),mul_zero]
    rfl
  · rename_i hz
    rw [stripe_incl f i (lt_of_not_ge hz),map_zero]
    rfl

lemma main_zero (a : Primary d) (l : ℕ) : main a l (0 : Coord I d → K) = 0 := by
  have hs (i : I) z : stripe (0 : Coord I d → K) i z = 0 := rfl
  have hc (i : I) : constStripe (0 : Coord I d → K) i = 0 := by ext r;simp [constStripe]
  funext u
  simp [main,hs,hc]

lemma proj_incl (a : Primary d) (f : Low I d l → K) : proj a l (incl d l f) = f := by
  rw [proj,back_incl,main_zero,sub_zero]
  funext u
  simp only [trim,incl,dite_eq_left u.2.property]

lemma proj_main (a : Primary d) (l : ℕ) (f : Coord I d → K) :
    proj a l (main a l f) = 0 := by
  rw [proj,back_main,sub_self]
  rfl

lemma main_back_high (a : Primary d) (l : ℕ) (f : Coord I d → K) (u : Coord I d)
    (h : u.2 ∉ Finset.Ico (-((d*l:ℕ):ℤ)) (l:ℤ)) :
    main a l (back a l f) u = f u := by
  have hc : a.c ≠ 0 := norm_pos_iff.mp (by rw [a.norm];norm_num)
  rw [mem_Ico] at h
  rw [main]
  split
  · rename_i hz
    simp only [back]
    rw [ite_eq_left (by omega),sub_add_cancel,mul_inv_cancel_left₀ hc]
  · rename_i hz
    have hh : u.2 < -((d*l:ℕ):ℤ) := by omega
    rw [ite_eq_left hh,stripe_back a l f _ hh,LinearEquiv.apply_symm_apply]
    rfl

lemma decomp (a : Primary d) (l : ℕ) (f : Coord I d → K) :
    main a l (back a l f) + incl d l (proj a l f) = f := by
  funext u
  rw [Pi.add_apply,incl]
  split
  · simp only [proj,trim,Pi.sub_apply]
    abel
  · rename_i h
    rw [add_zero,main_back_high a l f u h]

theorem split_main (a : Primary d) (hl : 0 < l) (hb : ∀ i, 0 < b i) (hρ : 0 < ρ) :
    Split (wt b ρ d) (lowWt b ρ d l) (main a l) (ρ^(d*l)) (back a l)
      (incl d l) (proj a l) :=
  ⟨pow_pos hρ _,main_op a hl hb hρ,back_op a l hb hρ,incl_op _ _ _ _,proj_op a hl hb hρ,
    fun _ => back_main _ _ _,fun _ => back_incl _ _,fun _ => proj_main _ _ _,
    fun _ => proj_incl _ _,fun _ => decomp _ _ _⟩


end
end FullMoment.Affine.HVar.TBlock

namespace FullMoment.Affine.HVar.TBlock
open Filter Topology Finset Polynomial
open scoped Classical
noncomputable section

variable {I : Type} {D : Polynomial K} (hd : Mono D) {b : I → ℝ} {ρ L : ℝ}
    {f g : UVCore I D → K}

def lastR : Fin D.natDegree := ⟨D.natDegree-1,by have := hd.pos;omega⟩

def predR (r : Fin D.natDegree) : Fin D.natDegree := ⟨r.val-1,by omega⟩

def prev (u : UVCore I D) : UVCore I D :=
  if u.1.2.val = 0 then ((u.1.1,lastR hd),u.2-1)
  else ((u.1.1,predR u.1.2),u.2)

def forward (f : UVCore I D → K) (u : UVCore I D) : K :=
  if 0 ≤ u.2 ∧ 0 < deg u.1.2 u.2 then f (prev hd u) else 0

def companion (x : Fin D.natDegree → K) (r : Fin D.natDegree) : K :=
  (if r.val = 0 then 0 else x (predR r)) - D.coeff r.val * x (lastR hd)

lemma plain_last (f : UVCore I D → K) (u : UVCore I D) :
    plainMulPart hd (lastR hd) f u =
      (if u.1.2.val = 0 then f ((u.1.1,lastR hd),u.2-1) else 0) -
        D.coeff u.1.2.val * f ((u.1.1,lastR hd),u.2) := by
  have h : ¬ (lastR hd).val + 1 < D.natDegree := by simp [lastR];omega
  rw [plainMulPart,dite_eq_right h,Pi.sub_apply,Finset.sum_apply]
  simp [plainShift,plainPart,firstFin]
  simp [Fin.ext_iff]

lemma plain_rest (f : UVCore I D → K) (u : UVCore I D) :
    (∑ r ∈ univ.erase (lastR hd), plainMulPart hd r f u) =
      if u.1.2.val = 0 then 0 else f ((u.1.1,predR u.1.2),u.2) := by
  have part (r : Fin D.natDegree) (hr : r ∈ univ.erase (lastR hd)) :
      plainMulPart hd r f u =
      if u.1.2.val = r.val+1 then f ((u.1.1,r),u.2) else 0 := by
    have hh := (mem_erase.mp hr).1
    have hl : r.val+1 < D.natDegree := by
      by_contra hn
      exact hh (Fin.ext (by simp only [lastR];omega))
    simp only [plainMulPart,dite_eq_left hl,plainPart,Fin.ext_iff]
  split
  · rename_i h
    exact sum_eq_zero fun r hr => by rw [part r hr,ite_eq_right (by omega)]
  · rename_i h
    have hp : predR u.1.2 ∈ univ.erase (lastR hd) := by
      apply mem_erase.mpr
      exact ⟨by rw [Ne,Fin.ext_iff];simp only [lastR,predR];omega,mem_univ _⟩
    rw [sum_eq_single_of_mem _ hp,part _ hp,
      ite_eq_left (show u.1.2.val = (predR u.1.2).val+1 by simp only [predR];omega)]
    intro r hr hh
    rw [part r hr,ite_eq_right]
    intro he
    exact hh (Fin.ext (by simp only [predR];omega))

lemma plain_formula (f : UVCore I D → K) (u : UVCore I D) :
    plainMulT hd f u =
      f (prev hd u) - D.coeff u.1.2.val * f ((u.1.1,lastR hd),u.2) := by
  rw [plainMulT,Finset.sum_apply,← sum_erase_add _ _ (mem_univ (lastR hd)),
    plain_rest,plain_last,prev]
  split <;> ring

lemma companion_formula (f : UVCore I D → K) (i : I) (z : ℤ) (r : Fin D.natDegree) :
    plainMulT hd f ((i,r),z) =
      companion hd (stripe f i z) r +
      if r.val = 0 then f ((i,lastR hd),z-1) else 0 := by
  rw [plain_formula,companion]
  by_cases hr : r.val = 0 <;> simp only [prev,stripe,hr,ite_true,ite_false] <;> ring

lemma prev_good (u : UVCore I D) (h : 0 ≤ u.2 ∧ 0 < deg u.1.2 u.2) :
    0 ≤ (prev hd u).2 ∧ deg (prev hd u).1.2 (prev hd u).2 + 1 = deg u.1.2 u.2 := by
  have hd' := hd.pos
  unfold prev
  split
  · rename_i hr
    have hz : 0 < u.2 := by
      by_contra hh
      have hz : u.2 = 0 := by omega
      simpa [deg,hz,hr] using h.2
    have ht : u.2.toNat = (u.2-1).toNat + 1 := by omega
    refine ⟨by simp only;omega,?_⟩
    simp only [deg,lastR,ite_eq_left (show 0 ≤ u.2-1 by omega),ite_eq_left h.1,
      hr,ht,Nat.mul_add,Nat.mul_one]
    omega
  · rename_i hr
    refine ⟨h.1,?_⟩
    simp only [deg,predR,ite_eq_left h.1]
    omega

lemma prev_bad (u : UVCore I D) (h : ¬ (0 ≤ u.2 ∧ 0 < deg u.1.2 u.2)) :
    deg u.1.2 u.2 ≤ deg (prev hd u).1.2 (prev hd u).2 := by
  by_cases hz : 0 ≤ u.2
  · have := not_lt.mp (fun hh => h ⟨hz,hh⟩)
    omega
  unfold prev
  split
  · simp only [deg,ite_eq_right hz,ite_eq_right (show ¬ 0 ≤ u.2-1 by omega)]
    omega
  · simp only [deg,ite_eq_right hz]
    exact le_rfl

lemma size_lift (hb : ∀ i, 0 < b i) (hρ : 1 ≤ ρ) (hf : Size (wt b ρ D.natDegree) f L)
    (u v : UVCore I D) (k : ℕ) (hi : u.1.1 = v.1.1) (hk : deg u.1.2 u.2 ≤ deg v.1.2 v.2 + k) :
    ‖f v‖ * wt b ρ D.natDegree u ≤ ρ^k * L := by
  unfold wt
  rw [hi,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ hk)
    (mul_nonneg (norm_nonneg _) (hb _).le)).trans ?_
  rw [pow_add,← mul_assoc,mul_comm _ (ρ^k),mul_assoc ‖f v‖]
  exact mul_le_mul_of_nonneg_left (hf v) (pow_nonneg (zero_le_one.trans hρ) _)

lemma prev_index (u : UVCore I D) : u.1.1 = (prev hd u).1.1 := by
  rw [prev]; split <;> rfl

lemma forward_size (hb : ∀ i, 0 < b i) (hρ : 1 ≤ ρ) (hL : 0 ≤ L)
    (hf : Size (wt b ρ D.natDegree) f L) :
    Size (wt b ρ D.natDegree) (forward hd f) (ρ*L) := by
  intro u
  rw [forward]
  split
  · rename_i h
    simpa only [pow_one] using size_lift hb hρ hf u _ 1 (prev_index hd u) (prev_good hd u h).2.ge
  rw [norm_zero,zero_mul]
  exact mul_nonneg (zero_le_one.trans hρ) hL

lemma forward_error (hb : ∀ i, 0 < b i) (hρ : 1 ≤ ρ)
    (hf : Size (wt b ρ D.natDegree) f L) :
    Size (wt b ρ D.natDegree) (plainMulT hd f - forward hd f) L := by
  intro u
  have hp := (wt_pos hb (zero_lt_one.trans_le hρ) u).le
  have ht : deg u.1.2 u.2 ≤ deg (lastR hd) u.2 + 0 := by
    simp only [deg,lastR,add_zero]
    split <;> omega
  have hv : ‖D.coeff u.1.2.val * f ((u.1.1,lastR hd),u.2)‖ * wt b ρ D.natDegree u ≤ L := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) (hd.norm _)) hp).trans ?_
    simpa only [pow_zero,one_mul] using
      size_lift hb hρ hf u ((u.1.1,lastR hd),u.2) 0 rfl ht
  rw [Pi.sub_apply,plain_formula,forward]
  split
  · rwa [sub_right_comm,sub_self,zero_sub,norm_neg]
  rename_i h
  rw [sub_zero,sub_eq_add_neg]
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hp).trans ?_
  rw [max_mul_of_nonneg _ _ hp,norm_neg]
  refine max_le ?_ hv
  simpa only [pow_zero,one_mul] using
    size_lift hb hρ hf u _ 0 (prev_index hd u) (by rw [add_zero];exact prev_bad hd u h)

lemma deg_lt {r s : Fin D.natDegree} {y z : ℤ} (hy : 0 ≤ y) (hyz : y < z) :
    deg r y < deg s z := by
  have h := Nat.mul_le_mul_left D.natDegree (show y.toNat+1 ≤ z.toNat by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  rw [deg,deg,ite_eq_left hy,ite_eq_left (show 0 ≤ z by omega)]
  omega

lemma deg_inj {r s : Fin D.natDegree} {y z : ℤ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : deg r y = deg s z) : r = s ∧ y = z := by
  rcases lt_trichotomy y z with h | rfl | h
  · exact False.elim ((deg_lt hy h).ne he)
  · simp only [deg,ite_eq_left hy,add_left_inj] at he
    exact ⟨Fin.ext he,rfl⟩
  · exact False.elim ((deg_lt hz h).ne he.symm)

lemma forward_hit (f : UVCore I D → K) (u v : UVCore I D) (n : ℕ)
    (hu : 0 ≤ u.2) (hv : 0 ≤ v.2) (hi : u.1.1 = v.1.1)
    (he : deg u.1.2 u.2 = deg v.1.2 v.2 + n) : (forward hd)^[n] f u = f v := by
  induction n generalizing u with
  | zero =>
    obtain ⟨h1,h2⟩ := deg_inj hu hv he
    rw [Function.iterate_zero_apply,show u = v from Prod.ext (Prod.ext hi h1) h2]
  | succ n ih =>
    have h : 0 ≤ u.2 ∧ 0 < deg u.1.2 u.2 := ⟨hu,by omega⟩
    obtain ⟨hp,hp'⟩ := prev_good hd u h
    rw [Function.iterate_succ_apply',forward,ite_eq_left h]
    exact ih _ hp ((prev_index hd u).symm.trans hi) (by omega)

lemma forward_miss (f : UVCore I D → K) (u : UVCore I D) (n : ℕ)
    (he : deg u.1.2 u.2 < n) : (forward hd)^[n] f u = 0 := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply',forward]
    split
    · rename_i h
      have := (prev_good hd u h).2
      exact ih _ (by omega)
    · rfl

lemma forward_shift (f : UVCore I D → K) {l : ℕ} (hl : 0 < l) (u : UVCore I D) :
    (forward hd)^[D.natDegree*l] f u =
      if (l:ℤ) ≤ u.2 then f (u.1,u.2-l) else 0 := by
  split
  · rename_i hz
    apply forward_hit hd f u (u.1,u.2-l) _ (by omega) (show 0 ≤ u.2-l by omega) rfl
    simpa only [sub_add_cancel] using deg_step u.1.2 (z := u.2-l) (by omega) l
  · rename_i hz
    by_cases h : 0 ≤ u.2
    · apply forward_miss
      have ht := deg_lt (r := u.1.2) (s := firstFin hd) h (lt_of_not_ge hz)
      simpa only [deg,firstFin,ite_eq_left h,ite_eq_left (Int.natCast_nonneg l),
        Int.toNat_natCast,zero_add] using ht
    · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hd.pos hl).ne'
      rw [hn,Function.iterate_succ_apply',forward,ite_eq_right (fun hh => h hh.1)]

lemma forward_op (hb : ∀ i, 0 < b i) (hρ : 1 ≤ ρ) :
    Op (wt b ρ D.natDegree) (wt b ρ D.natDegree) ρ (forward hd) where
  nonneg := zero_le_one.trans hρ
  add _ _ := by
    funext u
    simp only [forward,Pi.add_apply]
    split <;> simp
  smul _ _ _ := by
    funext u
    simp only [forward,Pi.smul_apply]
    split <;> simp
  bound hL hf := forward_size hd hb hρ hL hf

lemma difference_op (hb : ∀ i, 0 < b i) (hρ : 1 ≤ ρ) :
    Op (wt b ρ D.natDegree) (wt b ρ D.natDegree) 1
      (fun x => plainMulT hd x - forward hd x) where
  nonneg := zero_le_one
  add hx hy := by
    rw [(band_plainMulT (fun _ : I => 0) hd).add,(forward_op hd hb hρ).add hx hy]
    abel
  smul a _ hx := by
    rw [(band_plainMulT (fun _ : I => 0) hd).smul,(forward_op hd hb hρ).smul _ hx,smul_sub]
  bound _ hf := by rw [one_mul];exact forward_error hd hb hρ hf

lemma plain_op (hb : ∀ i, 0 < b i) (hρ : 1 ≤ ρ) :
    Op (wt b ρ D.natDegree) (wt b ρ D.natDegree) ρ (plainMulT hd) := by
  have hw := wt_pos (d := D.natDegree) hb (zero_lt_one.trans_le hρ)
  have h := (difference_op hd hb hρ).plus (forward_op hd hb hρ) hw
  rw [max_eq_right hρ] at h
  exact h.congr hw (fun x _ => sub_add_cancel _ _)

lemma op_iterate {w : I → ℝ} {F : (I → K) → I → K}
    (h : Op w w ρ F) (n : ℕ) : Op w w (ρ^n) (F^[n]) := by
  induction n with
  | zero => rw [Function.iterate_zero,pow_zero];exact Op.id _
  | succ n ih =>
    rw [Function.iterate_succ',pow_succ']
    exact h.comp ih

lemma op_iter_difference {w : I → ℝ} {F G : (I → K) → I → K}
    (hw : ∀ i, 0 < w i) (h : Op w w ρ F) (hg : Op w w ρ G)
    (he : Op w w 1 (fun x => F x - G x)) (n : ℕ) (hn : 0 < n) :
    Op w w (ρ^(n-1)) (fun x => F^[n] x - G^[n] x) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.add_sub_cancel]
    by_cases hn : n = 0
    · simpa only [hn,pow_zero,zero_add,Function.iterate_one] using he
    have h0 := h.comp (ih (by omega))
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)] at h0
    have h1 := he.comp (op_iterate hg n)
    rw [one_mul] at h1
    have ht := h0.plus h1 hw
    rw [max_self] at ht
    apply ht.congr hw
    intro x hx
    simp only [Function.comp_apply,Function.iterate_succ_apply']
    rw [h.sub ((op_iterate h n).dom hx) ((op_iterate hg n).dom hx)]
    abel

def positive (d l : ℕ) (f : Coord I d → K) (u : Coord I d) : K :=
  if (l:ℤ) ≤ u.2 then f (u.1,u.2-l) else 0

theorem positive_error (hb : ∀ i, 0 < b i) (hρ : 1 ≤ ρ) {l : ℕ} (hl : 0 < l) :
    Op (wt b ρ D.natDegree) (wt b ρ D.natDegree) (ρ^(D.natDegree*l-1))
      (fun x => (plainMulT hd)^[D.natDegree*l] x - positive D.natDegree l x) := by
  have hw := wt_pos (d := D.natDegree) hb (zero_lt_one.trans_le hρ)
  apply (op_iter_difference hw (plain_op hd hb hρ) (forward_op hd hb hρ)
    (difference_op hd hb hρ) _ (Nat.mul_pos hd.pos hl)).congr hw
  intro x _
  rw [show (forward hd)^[D.natDegree*l] x = positive D.natDegree l x from funext (forward_shift hd x hl)]


end
end FullMoment.Affine.HVar.TBlock

namespace FullMoment.Affine.HVar.TBlock
open Filter Topology Finset Polynomial
open scoped Classical
noncomputable section

variable {I : Type} {D : Polynomial K} (hd : Mono D) {b : I → ℝ} {ρ L : ℝ}
    {f g : UVCore I D → K}

variable {x y : Fin D.natDegree → K}

lemma companion_add (x y : Fin D.natDegree → K) :
    companion hd (x+y) = companion hd x + companion hd y := by
  funext r
  simp only [companion,Pi.add_apply]
  split <;> ring

lemma companion_smul (c : K) (x : Fin D.natDegree → K) :
    companion hd (c • x) = c • companion hd x := by
  funext r
  simp only [companion,Pi.smul_apply,smul_eq_mul]
  split <;> ring

def companionMap : Module.End K (Fin D.natDegree → K) where
  toFun := companion hd
  map_add' := companion_add hd
  map_smul' := companion_smul hd

def matrix (P : Polynomial K) : Module.End K (Fin D.natDegree → K) := aeval (companionMap hd) P

lemma matrix_eval (P : Polynomial K) (x : Fin D.natDegree → K) :
    matrix hd P x = ∑ k ∈ range (P.natDegree+1), P.coeff k • (companion hd)^[k] x := by
  unfold matrix
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow,map_sum,LinearMap.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul,aeval_C,map_pow,aeval_X,mul_apply_eq_comp,pow_apply_eq_iterate]
  rfl

lemma companion_bound (hL : 0 ≤ L) (hx : ∀ r, ‖x r‖ ≤ L) (r : Fin D.natDegree) :
    ‖companion hd x r‖ ≤ L := by
  rw [companion,sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · split
    · rwa [norm_zero]
    exact hx _
  rw [norm_neg,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hd.norm _)).trans (hx _)

lemma companion_iter_bound (hL : 0 ≤ L) (hx : ∀ r, ‖x r‖ ≤ L) (k : ℕ) :
    ∀ r, ‖(companion hd)^[k] x r‖ ≤ L := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact companion_bound hd hL ih

lemma matrix_bound {P : Polynomial K} (hp : ∀ n, ‖P.coeff n‖ ≤ 1)
    (hL : 0 ≤ L) (hx : ∀ r, ‖x r‖ ≤ L) (r : Fin D.natDegree) :
    ‖matrix hd P x r‖ ≤ L := by
  rw [matrix_eval,Finset.sum_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hL
  intro k _
  rw [Pi.smul_apply,smul_eq_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hp _)).trans
    (companion_iter_bound hd hL hx k r)

lemma past_iter {i : I} {z : ℤ} (hL : 0 ≤ L)
    (hp : ∀ y < z, ∀ r, ‖f ((i,r),y)‖ ≤ L) (k : ℕ) :
    ∀ y < z, ∀ r, ‖(plainMulT hd)^[k] f ((i,r),y)‖ ≤ L := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    intro y hy r
    rw [Function.iterate_succ_apply',companion_formula]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact companion_bound hd (x := stripe _ i y) hL (ih y hy) r
    split
    · exact ih _ (by omega) _
    rwa [norm_zero]

lemma past_error {i : I} {z : ℤ} (hL : 0 ≤ L)
    (hp : ∀ y < z, ∀ r, ‖f ((i,r),y)‖ ≤ L)
    (hz : ∀ r, ‖f ((i,r),z) - x r‖ ≤ L) (k : ℕ) :
    ∀ r, ‖(plainMulT hd)^[k] f ((i,r),z) - (companion hd)^[k] x r‖ ≤ L := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    intro r
    let y := stripe ((plainMulT hd)^[k] f) i z
    let v := (companion hd)^[k] x
    have h : ‖companion hd y r - companion hd v r‖ ≤ L := by
      have hh := companion_bound hd (x := y-v) hL ih r
      change ‖companionMap hd (y-v) r‖ ≤ L at hh
      rw [map_sub,Pi.sub_apply] at hh
      exact hh
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      companion_formula,add_sub_right_comm]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h ?_)
    split
    · exact past_iter hd hL hp k _ (by omega) _
    rwa [norm_zero]

lemma matrix_error {P : Polynomial K} (hP : ∀ n, ‖P.coeff n‖ ≤ 1)
    {i : I} {z : ℤ} (hL : 0 ≤ L) (hp : ∀ y < z, ∀ r, ‖f ((i,r),y)‖ ≤ L)
    (hz : ∀ r, ‖f ((i,r),z) - x r‖ ≤ L) (r : Fin D.natDegree) :
    ‖plainPoly hd P f ((i,r),z) - matrix hd P x r‖ ≤ L := by
  rw [matrix_eval,plainPoly,Finset.sum_apply,Finset.sum_apply,← sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hL
  intro k _
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hP _)).trans
    (past_error hd hL hp hz k r)

lemma poly_size {P : Polynomial K} (hP : ∀ n, ‖P.coeff n‖ ≤ 1)
    (hb : ∀ i, 0 < b i) (hρ : 1 ≤ ρ) (hL : 0 ≤ L)
    (hf : Size (wt b ρ D.natDegree) f L) :
    Size (wt b ρ D.natDegree) (plainPoly hd P f) (ρ^P.natDegree * L) := by
  intro u
  have hw := wt_pos hb (zero_lt_one.trans_le hρ) u
  rw [plainPoly,Finset.sum_apply,← le_div_iff₀ hw]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hρ) _) hL) hw.le)
  intro k hk
  rw [le_div_iff₀ hw,Pi.smul_apply,smul_eq_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (hP k)) hw.le).trans ?_
  exact ((plain_op hd hb hρ).iter_size hL hf k u).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ (Nat.le_of_lt_succ (mem_range.mp hk))) hL)

lemma poly_op {P : Polynomial K} (hP : ∀ n, ‖P.coeff n‖ ≤ 1)
    (hb : ∀ i, 0 < b i) (hρ : 1 ≤ ρ) :
    Op (wt b ρ D.natDegree) (wt b ρ D.natDegree) (ρ^P.natDegree) (plainPoly hd P) where
  nonneg := pow_nonneg (zero_le_one.trans hρ) _
  add _ _ := (band_plainPoly (fun _ : I => 0) hd hP).add _ _
  smul a _ _ := (band_plainPoly (fun _ : I => 0) hd hP).smul a _
  bound hL hf := poly_size hd hP hb hρ hL hf

lemma flat_size (hb : ∀ i, 0 < b i) (hρ : 1 ≤ ρ)
    (hf : Size (wt b ρ D.natDegree) f L) : Size (wt b 1 D.natDegree) f L := by
  intro u
  refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (hf u)
  rw [wt,wt,one_pow,mul_one]
  exact le_mul_of_one_le_right (hb _).le (one_le_pow₀ hρ)

lemma poly_flat {P : Polynomial K} (hP : ∀ n, ‖P.coeff n‖ ≤ 1)
    (hb : ∀ i, 0 < b i) (hρ : 1 ≤ ρ) (hL : 0 ≤ L)
    (hf : Size (wt b ρ D.natDegree) f L) (i : I) (r : Fin D.natDegree) (z : ℤ) :
    ‖plainPoly hd P f ((i,r),z)‖ * b i ≤ L := by
  simpa only [wt,one_pow,mul_one,one_mul] using
    poly_size hd hP hb le_rfl hL (flat_size hb hρ hf) ((i,r),z)


end
end FullMoment.Affine.HVar.TBlock

namespace FullMoment.Affine.HVar.TBlock
open Filter Topology Finset Polynomial
open scoped Classical
noncomputable section

variable {I : Type} {D : Polynomial K} (hd : Mono D) {b : I → ℝ} {ρ L : ℝ}
    {f g : UVCore I D → K}

def negative (P : Polynomial K) (N : ℕ) (f : UVCore I D → K) (u : UVCore I D) : K :=
  if u.2 < -(N:ℤ) then matrix hd P (stripe f u.1.1 (u.2+N)) u.1.2
  else if u.2 = -(N:ℤ) then matrix hd P (constStripe f u.1.1) u.1.2 else 0

def shifted (P : Polynomial K) (N : ℕ) (f : UVCore I D → K) (u : UVCore I D) : K :=
  plainPoly hd P f (u.1,u.2+N)

lemma shifted_iter (P : Polynomial K) (N : ℕ) (f : UVCore I D → K) :
    shifted hd P N f = (plainUnshift D)^[N] (plainPoly hd P f) := by
  induction N with
  | zero => funext u; simp [shifted]
  | succ N ih =>
    rw [Function.iterate_succ_apply',← ih]
    funext u
    simp only [plainUnshift,shifted,Nat.cast_add,Nat.cast_one]
    rw [add_right_comm,add_assoc]

lemma negative_deep {P : Polynomial K} (hP : ∀ n, ‖P.coeff n‖ ≤ 1)
    (hb : ∀ i, 0 < b i) (hρ : 1 ≤ ρ) (hL : 0 ≤ L) (hf : Size (wt b ρ D.natDegree) f L)
    {N : ℕ} (hN : 0 < N) (i : I) (r : Fin D.natDegree) {z : ℤ} (hz : z ≤ -(N:ℤ)) :
    ‖shifted hd P N f ((i,r),z) - negative hd P N f ((i,r),z)‖ *
      wt b ρ D.natDegree ((i,r),z) ≤ ρ^(N-1) * L := by
  let W := wt b ρ D.natDegree ((i,r),z)
  let B := ρ^(N-1) * L / W
  have hr := zero_lt_one.trans_le hρ
  have hw : 0 < W := wt_pos hb hr _
  have hb' : 0 ≤ B := div_nonneg (mul_nonneg (pow_nonneg hr.le _) hL) hw.le
  have hh (s : Fin D.natDegree) (y : ℤ) (h : deg r z ≤ deg s y + (N-1)) :
      ‖f ((i,s),y)‖ ≤ B :=
    (le_div_iff₀ hw).mpr (size_lift hb hρ hf ((i,r),z) ((i,s),y) (N-1) rfl h)
  have hp : ∀ y < z+N, ∀ s, ‖f ((i,s),y)‖ ≤ B := by
    intro y hy s
    apply hh
    rw [deg,deg,ite_eq_right (show ¬ 0 ≤ z by omega),ite_eq_right (show ¬ 0 ≤ y by omega)]
    omega
  rw [← le_div_iff₀ hw]
  simp only [shifted,negative]
  split
  · apply matrix_error hd hP hb' hp _ r
    intro s
    rw [stripe,sub_self,norm_zero]
    exact hb'
  rename_i h
  have he : z = -(N:ℤ) := by omega
  rw [ite_eq_left he]
  apply matrix_error hd hP hb' hp _ r
  intro s
  rw [constStripe,he,neg_add_cancel]
  split
  · rw [sub_self,norm_zero];exact hb'
  rename_i hs
  rw [sub_zero]
  apply hh
  rw [he,deg_const _ _ hN]
  simp only [deg,ite_eq_left (le_refl (0:ℤ)),Int.toNat_zero,Nat.mul_zero,add_zero]
  omega

lemma negative_size {P : Polynomial K} (hP : ∀ n, ‖P.coeff n‖ ≤ 1)
    (hb : ∀ i, 0 < b i) (hρ : 1 ≤ ρ) (hL : 0 ≤ L) (hf : Size (wt b ρ D.natDegree) f L)
    {N : ℕ} (hN : P.natDegree < N) :
    Size (wt b ρ D.natDegree) (shifted hd P N f - negative hd P N f) (ρ^(N-1) * L) := by
  rintro ⟨⟨i,r⟩,z⟩
  rw [Pi.sub_apply]
  rcases le_or_gt z (-(N:ℤ)) with hz | hz
  · exact negative_deep hd hP hb hρ hL hf (by omega) i r hz
  simp only [shifted,negative,ite_eq_right (not_lt.mpr hz.le),ite_eq_right hz.ne',sub_zero]
  have hr := zero_lt_one.trans_le hρ
  by_cases h : 0 ≤ z
  · have he : wt b ρ D.natDegree ((i,r),z) ≤ wt b ρ D.natDegree ((i,r),z+N) := by
      simp only [wt,deg_step r h]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ (by omega)) (hb _).le
    exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans
      ((poly_size hd hP hb hρ hL hf ((i,r),z+N)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ (by omega)) hL))
  simp only [wt,deg,ite_eq_right h]
  rw [← mul_assoc,mul_comm _ (ρ^z.natAbs)]
  exact mul_le_mul (pow_le_pow_right₀ hρ (by omega)) (poly_flat hd hP hb hρ hL hf _ _ _)
    (mul_nonneg (norm_nonneg _) (hb _).le) (pow_nonneg hr.le _)

lemma negative_add (P : Polynomial K) (N : ℕ) (f g : UVCore I D → K) :
    negative hd P N (f+g) = negative hd P N f + negative hd P N g := by
  funext u
  simp only [negative,stripe_add,constStripe_add,map_add,Pi.add_apply]
  split_ifs <;> simp

lemma negative_smul (P : Polynomial K) (N : ℕ) (c : K) (f : UVCore I D → K) :
    negative hd P N (c • f) = c • negative hd P N f := by
  funext u
  simp only [negative,stripe_smul,constStripe_smul,map_smul,Pi.smul_apply]
  split_ifs <;> simp

theorem negative_error {P : Polynomial K} (hP : ∀ n, ‖P.coeff n‖ ≤ 1)
    (hb : ∀ i, 0 < b i) (hρ : 1 ≤ ρ) {N : ℕ} (hN : P.natDegree < N) :
    Op (wt b ρ D.natDegree) (wt b ρ D.natDegree) (ρ^(N-1))
      (fun x => shifted hd P N x - negative hd P N x) where
  nonneg := pow_nonneg (zero_le_one.trans hρ) _
  add {x y} hx hy := by
    have h : shifted hd P N (x+y) = shifted hd P N x + shifted hd P N y := by
      funext u
      rw [shifted,(poly_op hd hP hb hρ).add hx hy]
      rfl
    rw [h,negative_add]
    abel
  smul c x hx := by
    have h : shifted hd P N (c • x) = c • shifted hd P N x := by
      funext u
      rw [shifted,(poly_op hd hP hb hρ).smul c hx]
      rfl
    rw [h,negative_smul,smul_sub]
  bound hL hf := negative_size hd hP hb hρ hL hf hN


end
end FullMoment.Affine.HVar.TBlock
