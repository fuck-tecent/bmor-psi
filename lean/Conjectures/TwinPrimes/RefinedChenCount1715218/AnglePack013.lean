import Conjectures.TwinPrimes.RefinedChenCount1715218.CoverPack008

section PartAngleBasic

open Finset Real

namespace Chen1715.Cover.Angle

 
def count (high : Bool) : ℕ := if high then 40 else 5735
def lo (i : ℕ) : ℕ := 332800 + 20 * i
def hi (i : ℕ) : ℕ := lo i + 20
def a (high : Bool) : ℕ := if high then 332800 else 105000
def cap (high : Bool) (i : ℕ) : ℕ := if high then hi i else 332800
def b (high : Bool) (i : ℕ) : ℕ := min (cap high i) (1000000 - 2 * lo i)

 
def level (i : ℕ) : ℕ :=
  (if 7 * lo i < 3000000 then min (20 * (1000000 - hi i)) (4 * (2000000 + 3 * lo i))
   else min (5 * (1000000 + 3 * lo i)) (4 * (2000000 + 2 * lo i))) - 200

theorem valid {high : Bool} {i : ℕ} (h : i < count high) :
    0 < a high ∧ a high ≤ b high i ∧
    0 < lo i ∧ hi i + b high i < 1000000 ∧
    2 * lo i ≤ 1000000 ∧ 0 < level i := by
  have hi' : i < 5735 := by cases high <;> simp only [count,Bool.false_eq_true,ite_true,ite_false] at h <;> omega
  have hl : 332800 ≤ lo i ∧ lo i < 447500 := by unfold lo; omega
  have hu : hi i = lo i + 20 := rfl
  have hb : b high i ≤ 1000000 - 2 * lo i := min_le_right _ _
  refine ⟨?_,?_,by omega,by omega,by omega,?_⟩
  · cases high <;> decide
  · cases high <;> simp only [a,b,cap,count,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;>
      apply le_min <;> unfold lo at * <;> omega
  · unfold level
    split <;> omega

noncomputable section

def pt (i : ℕ) : ℝ := lo i / (1000000 : ℝ)

theorem pt_succ (i : ℕ) : pt (i+1) = hi i / (1000000 : ℝ) := by
  unfold pt hi lo
  push_cast
  ring

theorem grid_zero : pt 0 = beta := by norm_num [pt,lo,beta]

theorem level_bound {high : Bool} {i : ℕ} (h : i < count high) {t : ℝ}
    (hl : pt i ≤ t) (hu : t ≤ pt (i+1)) :
    (level i : ℝ) / 20000000 ≤ Triple.paidLevel t := by
  have hv := (valid h).2.2.2.1
  have hv' := (valid h).2.2.2.2.2
  have hh : hi i ≤ 1000000 := by omega
  rw [pt_succ] at hu
  unfold pt at hl
  have eq : (↑(level i) : ℝ) =
      (if 7 * lo i < 3000000 then
        min (20 * (1000000 - hi i : ℝ)) (4 * (2000000 + 3 * lo i : ℝ))
       else min (5 * (1000000 + 3 * lo i : ℝ)) (4 * (2000000 + 2 * lo i : ℝ))) - 200 := by
    unfold level at *
    rw [Nat.cast_sub (by omega)]
    split <;> simp only [Nat.cast_min, Nat.cast_mul, Nat.cast_sub hh, Nat.cast_add, Nat.cast_ofNat]
  rw [eq]
  unfold Triple.paidLevel Triple.tripleLevel Triple.pascadiLevel Triple.liLevel
  split_ifs with h₀ h₁ h₂
  · have hleft := min_le_left (20 * (1000000 - hi i : ℝ)) (4 * (2000000 + 3 * lo i : ℝ))
    have hright := min_le_right (20 * (1000000 - hi i : ℝ)) (4 * (2000000 + 3 * lo i : ℝ))
    rw [le_sub_iff_add_le, le_min_iff]
    constructor <;> linarith only [hleft,hright,hl,hu]
  · have hleft := min_le_left (20 * (1000000 - hi i : ℝ)) (4 * (2000000 + 3 * lo i : ℝ))
    rw [le_sub_iff_add_le, le_min_iff]
    constructor <;> linarith only [hleft,hu,h₁]
  · have hp : (3000000 : ℝ) ≤ 7 * lo i := by exact_mod_cast le_of_not_gt h₀
    have hleft := min_le_left (5 * (1000000 + 3 * lo i : ℝ)) (4 * (2000000 + 2 * lo i : ℝ))
    rw [le_sub_iff_add_le, le_min_iff]
    constructor <;> linarith only [hleft,hp,hl,h₂]
  · have hleft := min_le_left (5 * (1000000 + 3 * lo i : ℝ)) (4 * (2000000 + 2 * lo i : ℝ))
    have hright := min_le_right (5 * (1000000 + 3 * lo i : ℝ)) (4 * (2000000 + 2 * lo i : ℝ))
    rw [le_sub_iff_add_le, le_min_iff]
    constructor <;> linarith only [hleft,hright,hl]

end
end Chen1715.Cover.Angle

end PartAngleBasic

section PartAngleSlabs

open Finset Real

namespace Chen1715.Cover.Angle

noncomputable section

def tile (high : Bool) (i : ℕ) (h : i < count high) : Slab where
  aLo := a high / (1000000 : ℝ)
  aHi := b high i / (1000000 : ℝ)
  bLo := pt i
  bHi := pt (i+1)
  price := 40000000 / (level i : ℝ)
  aLo_pos := div_pos (Nat.cast_pos.mpr (valid h).1) (by norm_num)
  a_order := div_le_div_of_nonneg_right (Nat.cast_le.mpr (valid h).2.1) (by norm_num)
  bLo_pos := div_pos (Nat.cast_pos.mpr (valid h).2.2.1) (by norm_num)
  b_order := by
    rw [pt_succ,pt]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by norm_num)
  c_pos := by
    rw [pt_succ]
    have hh : (hi i : ℝ) + b high i < 1000000 := by exact_mod_cast (valid h).2.2.2.1
    linarith only [hh]
  price_nonneg := by positivity

 
def grid (high : Bool) : Finset ℕ := (Set.finite_Iio (count high)).toFinset

theorem grid_eq (high : Bool) : grid high = range (count high) := by
  ext i
  rw [grid,Set.Finite.mem_toFinset,Set.mem_Iio,mem_range]

def slab (high : Bool) (i : ℕ) : Slab :=
  if h : i < count high then tile high i h else tile false 0 (by decide)

theorem slab_eq {high : Bool} {i : ℕ} (h : i < count high) : slab high i = tile high i h :=
  dite_eq_left h

theorem price (high : Bool) : ∀ i ∈ grid high, (slab high i).CoversPrice := by
  intro i hi'
  have h : i < count high := mem_range.mp (grid_eq high ▸ hi' : i ∈ range (count high))
  rw [slab_eq h]
  intro t ht
  have h₀ : (0:ℝ) < level i := Nat.cast_pos.mpr (valid h).2.2.2.2.2
  have h₁ := level_bound h ht.1 ht.2
  change 2 / Triple.paidLevel t ≤ 40000000 / (level i : ℝ)
  apply le_trans (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by positivity : (0:ℝ) < level i / (20000000:ℝ)) h₁)
  rw [div_div_eq_mul_div,show (2 : ℝ) * 20000000 = 40000000 by norm_num]

private theorem pt_locate {y : ℝ} (h : pt 0 ≤ y) {k : ℕ} (hk : 0 < k) (hy : y ≤ pt k) :
    ∃ i < k, pt i ≤ y ∧ y ≤ pt (i+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h' : pt k ≤ y
    · exact ⟨k, Nat.lt_succ_self _, h', hy⟩
    · have hk' : 0 < k := Nat.pos_of_ne_zero fun e => h' (e.symm ▸ h)
      obtain ⟨i,hi',hl,hu⟩ := ih hk' (le_of_not_ge h')
      exact ⟨i,Nat.lt_succ_of_lt hi',hl,hu⟩

theorem covers (high : Bool) : SlabsCover (grid high) (slab high) high := by
  intro x y h
  obtain ⟨hz,hβ,hxy,hbound,hs⟩ := h
  have hy : y ≤ pt (count high) := by
    cases high <;> norm_num [pt,lo,count,zCut,beta] at hz hs ⊢ <;> linarith only [hz,hs,hbound]
  obtain ⟨i,hi',hl,hu⟩ :=
    pt_locate (grid_zero.symm ▸ hβ : pt 0 ≤ y) (by cases high <;> decide : 0 < count high) hy
  rw [grid_eq]
  refine ⟨i,mem_range.mpr hi',?_⟩
  rw [slab_eq hi']
  refine ⟨⟨?_,?_⟩,hl,hu⟩
  · change a high / (1000000 : ℝ) ≤ x
    cases high <;> norm_num [a,zCut,beta] at hz hs ⊢ <;> linarith only [hz,hs]
  · change x ≤ b high i / (1000000 : ℝ)
    have hc : x ≤ cap high i / (1000000 : ℝ) := by
      cases high
      · norm_num [cap,beta] at hs ⊢
        linarith only [hs]
      · rw [pt_succ] at hu
        exact hxy.trans hu
    have hc' : (x * 1000000 : ℝ) ≤ cap high i := (le_div_iff₀ (by norm_num)).mp hc
    rw [le_div_iff₀ (by norm_num),b,Nat.cast_min,Nat.cast_sub (valid hi').2.2.2.2.1]
    push_cast
    unfold pt at hl
    exact le_min hc' (by linarith only [hl,hbound])

end
end Chen1715.Cover.Angle

end PartAngleSlabs

section PartAngleExp

open Finset Real

namespace Chen1715.Cover.Angle

 
def coeff (y t : ℕ) : ℕ :=
  ((((y + 5*t)*y + 20*t^2)*y + 60*t^3)*y + 120*t^4)*y + 120*t^5

def unit : ℕ := 160000000

def denom : ℕ := 120*unit^5

private theorem coeff_le (y : ℕ) :
    (coeff y unit : ℝ) / denom ≤ exp (y / (160000000:ℝ)) := by
  apply le_trans _ (Real.sum_le_exp_of_nonneg
    (show 0 ≤ y / (160000000:ℝ) by positivity) 6)
  apply le_of_eq
  norm_num [coeff,denom,unit,Finset.sum_range_succ,Nat.factorial]
  ring

theorem by_exp {x z y : ℕ} (hx : 0 < x) (hz : 0 < z)
    (h : x*denom^16 ≤ z*(coeff y unit)^16) :
    log ((x : ℝ) / z) ≤ y / (10000000:ℝ) := by
  have hx' : (0:ℝ) < x := Nat.cast_pos.mpr hx
  have hz' : (0:ℝ) < z := Nat.cast_pos.mpr hz
  have den : (0:ℝ) < denom := Nat.cast_pos.mpr (by decide)
  rw [Real.log_le_iff_le_exp (by positivity)]
  calc
    _ ≤ ((coeff y unit : ℝ) / denom)^16 := by
      rw [div_pow,div_le_div_iff₀ hz' (by positivity),mul_comm _ (z : ℝ)]
      exact_mod_cast h
    _ ≤ exp (y / (160000000:ℝ))^16 := by
      gcongr
      exact coeff_le y
    _ = exp (y / (10000000:ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring

end Chen1715.Cover.Angle

end PartAngleExp

section PartAngleCost

open Finset Real

namespace Chen1715.Cover.Angle

def num (high : Bool) (i : ℕ) : ℕ :=
  b high i * (1000000 - hi i - a high)

def divr (high : Bool) (i : ℕ) : ℕ :=
  a high * (1000000 - hi i - b high i)

def weight (i : ℕ) : ℕ := level i * lo i * (1000000 - hi i)

 
def cost (i y : ℕ) : ℕ := 80000000000000000000 * y / weight i + 1

def check (high : Bool) (i y : ℕ) : Bool :=
  decide (num high i * denom^16 ≤ divr high i * (coeff y unit)^16)

theorem positive {high : Bool} {i : ℕ} (h : i < count high) :
    0 < num high i ∧ 0 < divr high i ∧ 0 < weight i := by
  obtain ⟨ha,hab,hl,hc,_,hp⟩ := valid h
  exact ⟨Nat.mul_pos (ha.trans_le hab) (by omega), Nat.mul_pos ha (by omega),
    Nat.mul_pos (Nat.mul_pos hp hl) (by omega)⟩

private theorem rescale (A B u : ℝ) :
    B/1000000*(1-u/1000000-A/1000000) / (A/1000000*(1-u/1000000-B/1000000)) =
      B*(1000000-u-A)/(A*(1000000-u-B)) := by
  rw [show B/1000000*(1-u/1000000-A/1000000) = B*(1000000-u-A)/1000000000000 by ring,
    show A/1000000*(1-u/1000000-B/1000000) = A*(1000000-u-B)/1000000000000 by ring,
    div_div_div_cancel_right₀ (by norm_num)]

private theorem scaled_price (p l u z : ℝ) (hu : u - l = 20) :
    40000000/p * (((u/1000000-l/1000000)/(l/1000000)) * (z / (1-u/1000000))) =
      800000000000000*z/(p*l*(1000000-u)) := by
  rw [← sub_div, hu, div_div_div_cancel_right₀ (by norm_num),
      show 1-u/1000000 = (1000000-u)/1000000 by ring,div_div_eq_mul_div,
      div_mul_div_comm (20:ℝ) l, div_mul_div_comm, ← mul_assoc p l]
  congr 1
  ring

theorem scaled {high : Bool} {i : ℕ} (h : i < count high) :
    (slab high i).price * (slab high i).mass =
    800000000000000 * log ((num high i : ℝ) / divr high i) / weight i := by
  obtain ⟨_,hab,_,hc,_,_⟩ := valid h
  have hu : hi i ≤ 1000000 := by omega
  have ha : a high ≤ 1000000 - hi i := by omega
  have hb : b high i ≤ 1000000 - hi i := by omega
  have he : (hi i : ℝ) - lo i = 20 := by rw [hi]; push_cast; ring
  rw [slab_eq h]
  simp only [Slab.mass,tile]
  rw [pt_succ,pt]
  rw [rescale,scaled_price _ _ _ _ he]
  simp only [num,divr,weight,Nat.cast_mul,Nat.cast_sub ha,Nat.cast_sub hb,Nat.cast_sub hu,
    Nat.cast_ofNat]

private theorem round_up {w : ℕ} (hw : 0 < w) (y : ℕ) :
    (800000000000000:ℝ)*(y/10000000) / w ≤
    ((↑(80000000000000000000 * y / w + 1 : ℕ) : ℝ) / 1000000000000) := by
  have ht := (Nat.lt_mul_div_succ (80000000000000000000*y) hw).le
  have hw' : (0:ℝ) < w := Nat.cast_pos.mpr hw
  rw [div_le_div_iff₀ hw' (by norm_num),mul_comm _ (w:ℝ),
    show (800000000000000:ℝ)*(y/10000000) * 1000000000000 = 80000000000000000000*y by ring]
  exact_mod_cast ht

theorem cost_le {high : Bool} {i y : ℕ} (h : i < count high)
    (hc : check high i y = true) :
    (slab high i).price * (slab high i).mass ≤ (cost i y : ℝ) / 1000000000000 := by
  obtain ⟨hx,hz,hw⟩ := positive h
  rw [scaled h]
  apply le_trans _ (round_up hw y)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by_exp hx hz (of_decide_eq_true hc)) (by norm_num)) (by positivity)

end Chen1715.Cover.Angle

end PartAngleCost

section PartAngleCert

open Finset Real

namespace Chen1715.Cover.Angle

def checks (high : Bool) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, y::ys => check high i y && checks high (i+1) ys

def bill : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, y::ys => cost i y + bill (i+1) ys

noncomputable def charge (high : Bool) (i : ℕ) : ℝ :=
  (slab high i).price * (slab high i).mass

 
structure Cert (high : Bool) (start len total : ℕ) : Prop where
  le : (∑ j ∈ range len, charge high (start + j)) ≤ total / (1000000000000:ℝ)

theorem Cert.join {high : Bool} {i n k x y : ℕ} (f : Cert high i n x)
    (g : Cert high (i+n) k y) : Cert high i (n+k) (x+y) := by
  constructor
  rw [sum_range_add,Nat.cast_add,add_div]
  apply add_le_add f.le
  simpa only [add_assoc] using g.le

private theorem certList (high : Bool) (i : ℕ) (ys : List ℕ) (h : i + ys.length ≤ count high)
    (hc : checks high i ys = true) : Cert high i ys.length (bill i ys) := by
  induction ys generalizing i with
  | nil =>
    constructor
    simp only [List.length_nil, range_zero,sum_empty,bill,Nat.cast_zero,zero_div,le_refl]
  | cons y ys ih =>
    rw [List.length_cons] at h
    rw [checks,Bool.and_eq_true] at hc
    have hg := ih (i+1) (by omega) hc.2
    have hf : Cert high i 1 (cost i y) := by
      constructor
      simpa only [range_one,sum_singleton,Nat.add_zero,charge] using
        cost_le (high := high) (i := i) (by omega) hc.1
    rw [List.length_cons,bill,Nat.add_comm ys.length 1]
    exact hf.join hg

theorem certificate {high : Bool} {i n x : ℕ} (ys : List ℕ)
    (h : i+n ≤ count high ∧ ys.length = n ∧ checks high i ys = true ∧ bill i ys = x) :
    Cert high i n x := by
  obtain ⟨hi,rfl,hc,rfl⟩ := h
  exact certList high i ys hi hc

theorem Cert.finish {high : Bool} {x : ℕ} (h : Cert high 0 (count high) x) :
    slabTotal (grid high) (slab high) ≤ x / (1000000000000:ℝ) := by
  simpa only [slabTotal,grid_eq,charge,Nat.zero_add] using h.le

end Chen1715.Cover.Angle

end PartAngleCert
