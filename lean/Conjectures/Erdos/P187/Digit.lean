import Conjectures.Erdos.P187.Combinatorics

section
namespace MultiScale187.Scale

def dim (j : ℕ) := 2^j
def powQ (j : ℕ) := 2^(20+15*j)
def place (j i : ℕ) := len j + powQ j*(i+1)
def cellsN (j : ℕ) := 2^(1600*j)

theorem dim_pos (j : ℕ) : 0 < dim j := Nat.two_pow_pos _
theorem powQ_pos (j : ℕ) : 0 < powQ j := Nat.two_pow_pos _
theorem place_pos (j i : ℕ) : 0 < place j i := Nat.add_pos_left (len_pos j) _

theorem twice_half (j i : ℕ) : 2*2^(place j i-1) = 2^place j i := by
  have hp := place_pos j i
  rw [mul_comm,← pow_succ,show place j i-1+1 = place j i by omega]

theorem twice_half_real (j i : ℕ) :
    (2:ℝ)*((2^(place j i-1):ℕ):ℝ) = (2:ℝ)^place j i := by
  exact_mod_cast twice_half j i

theorem digits (j : ℕ) : powQ j * dim j = 1048576 * len j := by
  unfold dim powQ len
  rw [← pow_add,show 20+15*j+j=20+16*j by omega,pow_add]
  norm_num

theorem base_room {j : ℕ} (hj : 21 ≤ j) :
    7+j+powQ j ≤ len j ∧ 16*j+2 ≤ len j := by
  have h : 2*(j+7) ≤ len j ∧ 16*j+2 ≤ len j := by
    have h1 : 16*j-1 < 2^(16*j-1) := Nat.lt_two_pow_self
    have h2 : len j = 2^(16*j-1) * 2 := by
      unfold len
      rw [← pow_succ,show 16*j-1+1=16*j by omega]
    omega
  have hq : 2*powQ j ≤ len j := by
    unfold powQ len
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem small_noise {j : ℕ} (hj : 21 ≤ j) :
    (dim j:ℝ)*((10*((2:ℝ)^powQ j))^2 * (1/(2:ℝ)^(len j+powQ j))) ≤ 1 := by
  have h1 : (100:ℝ)*(dim j:ℝ)*(2:ℝ)^powQ j ≤ (2:ℝ)^len j := by
    unfold dim
    push_cast
    calc
      _ ≤ (2:ℝ)^7 * 2^j * 2^powQ j := by gcongr; norm_num
      _ = 2^(7+j+powQ j) := by rw [pow_add,pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (base_room hj).1
  rw [mul_one_div,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,pow_add]
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ)≤2^powQ j)
  linarith only [h2]

noncomputable def active (j : ℕ) (hj : 21 ≤ j) : Layer where
  D := dim j
  A := 2^(2*len j)
  q := 2^powQ j
  B := 2^len j
  C := cellsN j
  E := 1/2^(len j+powQ j)
  m := fun i => 2^(place j i.val-1)
  N := fun i => place j i.val
  posA := by positivity
  posq := by positivity
  posB := by positivity
  posC := Nat.two_pow_pos _
  posm := fun _ => Nat.two_pow_pos _
  align := by
    intro i
    rw [twice_half_real,←pow_mul,←pow_add,←pow_add]
    unfold place
    congr 1
    omega
  small := by
    intro i
    rw [twice_half_real]
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    unfold place
    rw [mul_add,mul_one]
    omega
  cover := by
    intro i
    rw [twice_half_real,mul_one_div,div_self (by positivity)]
    norm_num
  noise := small_noise hj

theorem active_width {j : ℕ} (hj : 21 ≤ j) :
    (len j:ℝ)*(3*max (active j hj).E (1/((active j hj).C:ℝ))) < 1 := by
  have hpos : 0 < len j := len_pos j
  have hlt : 3*len j < 2^(len j+powQ j) ∧ 3*len j < cellsN j := by
    have h1 : 3*len j < 2^(16*j+2) := by
      rw [pow_add]
      change 3 * len j < len j * 4
      omega
    have hr := (base_room hj).2
    exact ⟨h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
      h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have hr1 : (3:ℝ)*len j < 2^(len j+powQ j) := by exact_mod_cast hlt.1
  have hr2 : (3:ℝ)*len j < cellsN j := by exact_mod_cast hlt.2
  change (len j:ℝ)*(3*max (1/2^(len j+powQ j)) (1/(cellsN j:ℝ))) < 1
  rw [← mul_assoc,mul_comm (len j:ℝ),mul_max_of_nonneg _ _ (by positivity),max_lt_iff]
  constructor
  · rwa [mul_one_div,div_lt_iff₀ (by positivity),one_mul]
  · rwa [mul_one_div,div_lt_iff₀ (by linarith only [hr2, Nat.cast_pos (α:=ℝ) |>.mpr hpos]),one_mul]

end MultiScale187.Scale
end

section
namespace MultiScale187.Scale
open Finset

theorem width_range {j d : ℕ} (hj : 21 ≤ j) (hlo : low j ≤ d) (hhi : d < low (j+1)) :
    (active j hj).A ≤ 2*(d:ℝ) ∧
    2*((len j:ℝ)*d) < (active j hj).A*(active j hj).q^(active j hj).D := by
  have hmin : 2^(2*len j) ≤ 2*d := by
    have h' : 2^(2*len j) ≤ low j := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have he : 2*len j+4*len (j+1) < 2*len j + powQ j * dim j := by
    rw [digits,len_succ]
    have hp := len_pos j
    omega
  have hmax : 2*(len j*d) < 2^(2*len j)*(2^powQ j)^dim j := by
    rw [←mul_assoc,←pow_mul,←pow_add]
    apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=2*len j)).le hhi.le)
    unfold low
    rw [←pow_add]
    exact Nat.pow_lt_pow_right (by decide) he
  change (2:ℝ)^(2*len j) ≤ 2*d ∧
    2*((len j:ℝ)*d) < 2^(2*len j)*(2^powQ j)^dim j
  exact ⟨by exact_mod_cast hmin,by exact_mod_cast hmax⟩

theorem active_no_three {j a d : ℕ} (hj : 21 ≤ j)
    (hlo : low j ≤ d) (hhi : d < low (j+1))
    {u v w : ℕ} (huv : u < v) (hvw : v < w) (hw : w < len j)
    (hab : (active j hj).key (a+u*d : ℕ) = (active j hj).key (a+v*d : ℕ))
    (hbc : (active j hj).key (a+v*d : ℕ) = (active j hj).key (a+w*d : ℕ)) : False := by
  let r := v-u
  let s := w-v
  have hr : 0 < r := by unfold r; omega
  have hs : 0 < s := by unfold s; omega
  have hn : (r:ℝ)+s ≤ (len j:ℝ) := by
    have hle : r+s ≤ len j := by unfold r s; omega
    exact_mod_cast hle
  obtain ⟨hmin,hmax⟩ := width_range hj hlo hhi
  have hd : 2*(((r:ℝ)+s)*d) < (active j hj).A*(active j hj).q^(active j hj).D :=
    lt_of_le_of_lt (by gcongr) hmax
  have hw' : ((r:ℝ)+s)*(3*max (active j hj).E (1/((active j hj).C:ℝ))) < 1 := by
    apply lt_of_le_of_lt _ (active_width hj)
    exact mul_le_mul_of_nonneg_right hn
      (mul_nonneg (by norm_num) (le_max_of_le_right (by positivity)))
  have hv : ((a+v*d:ℕ):ℝ) = ((a+u*d:ℕ):ℝ)+r*d := by
    have heq : a+v*d = a+u*d+r*d := by rw [add_assoc,←add_mul,show u+r=v by unfold r; omega]
    exact_mod_cast heq
  have hx : ((a+w*d:ℕ):ℝ) = ((a+u*d:ℕ):ℝ)+((r:ℝ)+s)*d := by
    have heq : a+w*d = a+u*d+(r+s)*d := by
      rw [add_assoc,←add_mul,show u+(r+s)=w by unfold r s; omega]
    exact_mod_cast heq
  rw [hv] at hab hbc
  rw [hx] at hbc
  exact (active j hj).no_three hr hs hmin hd hw' hab hbc

theorem card_at_most_two {T : Finset ℕ}
    (h : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u < v → v < w → False) :
    T.card ≤ 2 := by
  by_cases ht : T.Nonempty
  · let u := T.min' ht
    let w := T.max' ht
    have hs : T ⊆ {u,w} := by
      intro v hv
      have hu : u ≤ v := min'_le _ _ hv
      have hw : v ≤ w := le_max' _ _ hv
      simp only [mem_insert, mem_singleton]
      by_contra! hn
      exact h u (min'_mem _ _) v hv w (max'_mem _ _) (by omega) (by omega)
    exact (card_le_card hs).trans (by
      by_cases h' : u=w <;> simp [h'])
  · simp [not_nonempty_iff_eq_empty.mp ht]

theorem active_fiber {V : Type*} [DecidableEq V] {j a d : ℕ} (hj : 21 ≤ j)
    (hlo : low j ≤ d) (hhi : d < low (j+1)) (k : ℕ → V)
    (refines : ∀ u v, k u = k v → (active j hj).key u = (active j hj).key v)
    (z : V) :
    ((range (len j)).filter (fun i => k (a+i*d) = z)).card ≤ 2 := by
  apply card_at_most_two
  intro u hu v hv w hw huv hvw
  obtain ⟨_,hu'⟩ := mem_filter.mp hu
  obtain ⟨_,hv'⟩ := mem_filter.mp hv
  obtain ⟨hw0,hw'⟩ := mem_filter.mp hw
  exact active_no_three hj hlo hhi huv hvw (mem_range.mp hw0)
    (refines _ _ (hu'.trans hv'.symm)) (refines _ _ (hv'.trans hw'.symm))

end MultiScale187.Scale
end

section
namespace MultiScale187.Scale
open Finset Incidence
variable {V L : Type*} [DecidableEq V] [DecidableEq L]

theorem half_support {K : ℕ} (k : ℕ → V)
    (hm : ∀ z, ((range K).filter (fun j => k j = z)).card ≤ 2) :
    K ≤ 2*((range K).image k).card := by
  have h := card_eq_sum_card_fiberwise
    (show Set.MapsTo k (range K) ((range K).image k) from fun _ hj => mem_image_of_mem _ hj)
  rw [card_range] at h
  calc
    _ = _ := h
    _ ≤ ∑ _z ∈ (range K).image k, 2 := sum_le_sum (fun z _ => hm z)
    _ = _ := by simp [mul_comm]

theorem make_blocks {K r : ℕ} (hr : 0 < r) (hr' : 2*r ≤ K) (k : ℕ → V) (l : V → L)
    (F : Finset (Finset L))
    (hm : ∀ z, ((range K).filter (fun j => k j = z)).card ≤ 2)
    (hc : ∀ j, j+r ≤ K → Set.InjOn (l ∘ k) (Ico j (j+r)) ∧
      (Ico j (j+r)).image (l ∘ k) ∈ F) :
    Blocks l F ((range K).image k) := by
  let D (i : Fin (K/r)) := Ico (i.val*r) (i.val*r+r)
  let U (i : Fin (K/r)) := (D i).image k
  have hbound (i : Fin (K/r)) : i.val*r+r ≤ K := by
    rw [←Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ i.isLt).trans (Nat.div_mul_le_self _ _)
  have hsub (i) : D i ⊆ range K := fun _ hp =>
    mem_range.mpr ((mem_Ico.mp hp).2.trans_le (hbound i))
  have hgood (i) : Set.InjOn (l ∘ k) (D i) ∧ (D i).image (l ∘ k) ∈ F :=
    hc _ (hbound i)
  have hsize (i) : (U i).card = r := by
    unfold U
    rw [card_image_of_injOn (hgood i).1.of_comp]
    unfold D
    rw [Nat.card_Ico]
    omega
  refine ⟨K/r,U,?_,?_,?_⟩
  · intro i
    refine ⟨image_mono k (hsub i),?_,?_⟩
    · unfold U
      rw [coe_image]
      exact (hgood i).1.image_of_comp
    · unfold U
      rw [image_image]
      exact (hgood i).2
  · have hq : K < (K/r+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
    rw [add_mul,one_mul] at hq
    simp only [hsize,sum_const,card_fin,smul_eq_mul]
    have hk := card_image_le (s:=range K) (f:=k)
    rw [card_range] at hk
    omega
  · intro v _
    let T := (range K).filter (fun j => k j=v)
    have hs : (univ.filter (fun i => v ∈ U i)).image Fin.val ⊆ T.image (fun j => j/r) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,hj'⟩ := mem_image.mp ((mem_filter.mp hi).2)
      refine mem_image.mpr ⟨j,mem_filter.mpr ⟨hsub i hj,hj'⟩,?_⟩
      obtain ⟨hl,hu⟩ := mem_Ico.mp hj
      exact Nat.div_eq_of_lt_le hl (by rwa [add_mul,one_mul])
    have hb := card_le_card hs
    rw [card_image_of_injOn Fin.val_injective.injOn] at hb
    exact hb.trans (card_image_le.trans (hm v))

theorem core_support {j a d : ℕ} (hj : 21 ≤ j)
    (h : Core j a d) (k : ℕ → V)
    (refines : ∀ u v, k u = k v → (active j hj).key u = (active j hj).key v) :
    len j ≤ 2*((range (len j)).image (fun i => k (a+i*d))).card :=
  half_support _ (active_fiber hj h.1 h.2.1 k refines)

theorem core_blocks {j a d r : ℕ} (hj : 21 ≤ j)
    (h : Core j a d) (k : ℕ → V)
    (refines : ∀ u v, k u = k v → (active j hj).key u = (active j hj).key v)
    (l : V → L) (F : Finset (Finset L))
    (hr : 0 < r) (hr' : 2*r ≤ len j)
    (hc : ∀ t, t+r ≤ len j → Set.InjOn (fun i => l (k (a+i*d))) (Ico t (t+r)) ∧
      (Ico t (t+r)).image (fun i => l (k (a+i*d))) ∈ F) :
    Blocks l F ((range (len j)).image (fun i => k (a+i*d))) :=
  make_blocks hr hr' _ _ F (active_fiber hj h.1 h.2.1 k refines) hc

end MultiScale187.Scale
end

section
namespace MultiScale187

theorem mesh_gap {S : ℤ} {x y : ℝ} (h : mesh S x = mesh S y) :
    ∃ k : ℤ, |(y-x) - (k:ℝ)*S| < 1 := by
  let k := ⌊y⌋ / S - ⌊x⌋ / S
  have he : ⌊y⌋ - ⌊x⌋ = k*S := by
    unfold mesh at h
    unfold k
    rw [sub_mul]
    linarith only [Int.emod_add_ediv_mul ⌊y⌋ S,Int.emod_add_ediv_mul ⌊x⌋ S,h]
  have he' : (⌊y⌋:ℝ)-(⌊x⌋:ℝ)=(k:ℝ)*S := by exact_mod_cast he
  refine ⟨k,?_⟩
  rw [abs_lt]
  constructor <;> linarith only [he',Int.floor_le x,Int.floor_le y,Int.lt_floor_add_one x,
    Int.lt_floor_add_one y]

theorem return_of_repeat {S : ℤ} {x y e f : ℝ}
    (he : 0 ≤ e ∧ e ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1)
    (h : mesh S (x-e) = mesh S (y-f)) :
    ∃ k : ℤ, |y-x-(k:ℝ)*S| ≤ 2 := by
  obtain ⟨k,hk⟩ := mesh_gap h
  refine ⟨k,?_⟩
  rw [abs_lt] at hk
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,hf.1,hf.2,hk.1,hk.2]

namespace Scale

/-- A common approximate return for all specified coordinates. -/
def Returns {ι : Type*} (S : ι → ℤ) (d : ι → ℝ) (h : ℕ) : Prop :=
  ∀ i, ∃ k : ℤ, |(h:ℝ)*d i - (k:ℝ)*S i| ≤ 2

theorem no_return_inj {ι L : Type*} {S : ι → ℤ} {d : ι → ℝ} (l : ℕ → L)
    (x : ι → ℝ) (e : ι → ℕ → ℝ) {K r : ℕ}
    (he : ∀ i j, j < K → 0 ≤ e i j ∧ e i j ≤ 1)
    (hm : ∀ u v, u < K → v < K → l u = l v → ∀ i,
      mesh (S i) (x i+u*d i-e i u) = mesh (S i) (x i+v*d i-e i v))
    (hmin : ∀ h, 0 < h → h < r → ¬Returns S d h)
    (t : ℕ) (ht : t+r ≤ K) : Set.InjOn l (Finset.Ico t (t+r)) := by
  have aux (u v : ℕ) (hu : u ∈ Finset.Ico t (t+r)) (hv : v ∈ Finset.Ico t (t+r))
      (hl : l u = l v) (huv : u < v) : False := by
    obtain ⟨hu0,hu1⟩ := Finset.mem_Ico.mp hu
    obtain ⟨hv0,hv1⟩ := Finset.mem_Ico.mp hv
    apply hmin (v-u) (by omega) (by omega)
    intro i
    obtain ⟨k,hk⟩ := return_of_repeat (he i u (by omega)) (he i v (by omega))
      (hm u v (by omega) (by omega) hl i)
    refine ⟨k,?_⟩
    rwa [Nat.cast_sub huv.le,sub_mul,←show x i + v*d i - (x i+u*d i) = v*d i-u*d i by ring]
  intro u hu v hv hl
  rcases lt_trichotomy u v with h | h | h
  · exact (aux u v hu hv hl h).elim
  · exact h
  · exact (aux v u hv hu hl.symm h).elim

theorem return_lift {h C lam : ℕ} {z : ℝ} (hh : 0 < h) (hc : 0 < C)
    (hdiv : h ∣ lam)
    (hret : ∃ k : ℤ, |(h:ℝ)*(C*z) - (k:ℝ)*(lam*C:ℝ)| ≤ 2) :
    ∃ k : ℤ, |z-(k:ℝ)| ≤ 2/(h*C:ℝ) := by
  obtain ⟨k,hk⟩ := hret
  obtain ⟨m,hm⟩ := hdiv
  refine ⟨k*m,?_⟩
  rw [le_div_iff₀ (by positivity : (0:ℝ)<h*C)]
  rw [hm] at hk
  push_cast at hk ⊢
  have hq : (h:ℝ)*(C*z) - (k:ℝ)*(h*m*C) = (z-k*m)*(h*C) := by ring
  rwa [hq,abs_mul,abs_of_pos (by positivity : (0:ℝ)<h*C)] at hk
end Scale
end MultiScale187
end

section
namespace MultiScale187
namespace Layer

variable (L : Layer)
noncomputable def period (i : Fin L.D) := L.A * L.q^(i.val+1)
noncomputable def slope (i : Fin L.D) (d : ℝ) := (L.C:ℝ)*(d/L.period i)
noncomputable def xerr (i : Fin L.D) (a : ℝ) :=
  (L.C:ℝ)*(Int.fract (a/L.B)*L.eps i)
noncomputable def xcell (S : ℤ) (a : ℝ) (i : Fin L.D) : ℤ :=
  mesh S ((L.C:ℝ)*((⌊a/L.B⌋:ℝ)/(2*L.m i)))

theorem pos_period (i : Fin L.D) : 0 < L.period i :=
  mul_pos L.posA (pow_pos L.posq _)

theorem norm_eps (i : Fin L.D) : L.eps i * L.period i = L.B := by
  unfold eps period
  rw [L.align,←mul_assoc,one_div,inv_mul_cancel₀ (by have hh := L.posm i; positivity),one_mul]

theorem raw_xcell (S : ℤ) (a : ℝ) (i : Fin L.D) :
    L.xcell S a i = mesh S (L.slope i a - L.xerr i a) := by
  unfold xcell slope xerr eps period
  rw [L.align,mul_comm (2*(L.m i:ℝ)) L.B,←div_div a L.B,←mul_sub,mul_one_div,←sub_div]
  unfold Int.fract
  rw [sub_sub_cancel]

theorem ap_xcell (S : ℤ) (a d : ℝ) (n : ℕ) (i : Fin L.D) :
    L.xcell S (a+n*d) i =
      mesh S (L.slope i a + n*L.slope i d - L.xerr i (a+n*d)) := by
  rw [L.raw_xcell]
  unfold slope
  rw [add_div,mul_div_assoc,mul_add,mul_left_comm (L.C:ℝ) (n:ℝ)]

theorem ap_y (a d : ℝ) (n : ℕ) (i : Fin L.D) (z : ℤ) :
    L.rounded (a+n*d) i =
      center (a/L.period i + n*(d/L.period i-z)) -
      Int.fract ((a+n*d)/L.B)*L.eps i := by
  rw [L.rounding]
  have he : a/L.period i + n*(d/L.period i-z) = (a+n*d)/L.period i - ((n*z:ℤ):ℝ) := by
    push_cast
    ring
  rw [he]
  unfold exactY geomCoord period center
  rw [sub_add_eq_add_sub,Int.floor_sub_intCast,Int.cast_sub]
  ring

end Layer

namespace Scale

def dilation (j : ℕ) := (2^(4*j)).factorial
def grids (j : ℕ) : ℤ := (dilation j : ℤ) * cellsN j

theorem mesh_room {j : ℕ} (hj : 21 ≤ j) : 1600*j ≤ len j := by
  calc
    1600*j ≤ 2048*2^j := Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le
    _ = 2^(11+j) := by rw [pow_add]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem error_small {j : ℕ} (hj : 21 ≤ j) (i : Fin (active j hj).D) (n : ℝ) :
    0 ≤ (active j hj).xerr i n ∧ (active j hj).xerr i n ≤ 1 := by
  let L := active j hj
  have hce : (L.C:ℝ)*L.eps i ≤ 1 := by
    change ((2^(1600*j):ℕ):ℝ)*(1/(2*((2^(place j i.val-1):ℕ):ℝ))) ≤ 1
    rw [twice_half_real,mul_one_div,div_le_iff₀ (by positivity),one_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) ((mesh_room hj).trans (Nat.le_add_right _ _))
  have hp := L.eps_pos i
  unfold Layer.xerr
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Int.fract_nonneg _) hp.le),
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hp.le (Int.fract_lt_one _).le)
      (Nat.cast_nonneg _)).trans hce⟩

theorem large_lift {j s h : ℕ} (hs : 21 ≤ s)
    (hl : 12*j ≤ 16*s) (hh : 0 < h) (hshort : h ≤ 2^(3*j))
    (d : ℝ) (i : Fin (active s hs).D)
    (hret : ∃ k : ℤ, |(h:ℝ)*(active s hs).slope i d-(k:ℝ)*grids s| ≤ 2) :
    ∃ z : ℤ, |d / (active s hs).period i - (z:ℝ)| ≤ 2/(h*(active s hs).C:ℝ) := by
  have hdiv : h ∣ dilation s := Nat.dvd_factorial hh
    (hshort.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  apply return_lift hh (active s hs).posC hdiv
  simpa [grids,Layer.slope,active] using hret

theorem nested {j : ℕ} (hj : 21 ≤ j) (i k : Fin (active j hj).D) (hik : i < k) :
    ∃ m : ℕ, (active j hj).period k = (2*m:ℝ)*(active j hj).period i := by
  let l := powQ j*(k.val-i.val)
  have hn : 0 < l := Nat.mul_pos (powQ_pos _) (Nat.sub_pos_of_lt hik)
  have he : powQ j*(k.val+1) = l + powQ j*(i.val+1) := by
    unfold l
    rw [←mul_add]
    congr 1
    have hh : i.val < k.val := hik
    omega
  refine ⟨2^(l-1),?_⟩
  change (2:ℝ)^(2*len j)*(2^powQ j)^(k.val+1) =
    (2*((2^(l-1):ℕ):ℝ))*(2^(2*len j)*(2^powQ j)^(i.val+1))
  push_cast
  rw [←pow_mul,←pow_mul,he,pow_add,mul_comm (2:ℝ) (2^(l-1)),←pow_succ,
    show l-1+1=l by omega]
  ring

end Scale
end MultiScale187
end

section
namespace MultiScale187

theorem speed_bounds {C K : ℕ} {V eps : ℝ}
    (hk : 0 < K) (hC : 8*K ≤ C) (he : 0 < eps) (hv : 3*eps ≤ V)
    (hu : V ≤ 2/(C:ℝ)) :
    (K:ℝ)*V+eps < 1/2 ∧ ((K:ℝ)*V+eps)/C < V-eps := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hC' : (8:ℝ)*K ≤ C := by exact_mod_cast hC
  have hp : (0:ℝ) < C := by linarith only [hk',hC']
  have hv' : 0 < V := by linarith only [he,hv]
  have h0 : 2*K*V ≤ (C:ℝ)*V/4 := by
    linarith only [mul_le_mul_of_nonneg_right hC' hv'.le]
  have h1 : (K:ℝ)*V + eps < (C:ℝ)*V/4 := by
    linarith only [h0,le_mul_of_one_le_left hv'.le hk',he,hv]
  rw [le_div_iff₀ hp] at hu
  refine ⟨by linarith only [h1,hu],?_⟩
  rw [div_lt_iff₀ hp]
  linarith only [h1,mul_le_mul_of_nonneg_right hv hp.le,mul_pos hp hv']

theorem int_gap {K : ℕ} (i j : Fin K) :
    |(i.val:ℝ)-j.val| ≤ K ∧ (i ≠ j → 1 ≤ |(i.val:ℝ)-j.val|) := by
  constructor
  · rw [abs_sub_le_iff]
    have hi : (i.val:ℝ) < K := by exact_mod_cast i.isLt
    have hj : (j.val:ℝ) < K := by exact_mod_cast j.isLt
    constructor <;> linarith only [hi,hj,Nat.cast_nonneg (α:=ℝ) i.val,Nat.cast_nonneg (α:=ℝ) j.val]
  · intro h
    have he : (i.val:ℤ)-j.val ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs he

namespace Layer

variable {K : ℕ} (L : Layer) (a d : ℝ) (z : Fin L.D → ℤ)
noncomputable def velocity (i : Fin L.D) := d/L.period i-(z i:ℝ)
noncomputable def path (i : Fin L.D) (j : Fin K) :=
  a/L.period i + (j.val:ℝ)*L.velocity d z i
noncomputable def loss (i : Fin L.D) (j : Fin K) :=
  Int.fract ((a+j.val*d)/L.B) * L.eps i
noncomputable def observed (i : Fin L.D) (j : Fin K) :=
  ycell (L.N i) L.C (L.eps i) (L.rounded (a+j.val*d) i)

def HasJump (i : Fin L.D) (K : ℕ) :=
  ∃ p q : Fin K, cut (L.path a d z i p) ≠ cut (L.path a d z i q)

theorem path_dist (i : Fin L.D) (p q : Fin K) :
    |L.path a d z i p - L.path a d z i q| = |(p.val:ℝ)-q.val| * |L.velocity d z i| := by
  unfold path
  rw [add_sub_add_left_eq_sub,←sub_mul,abs_mul]

theorem fast_jump (i : Fin L.D) (hK : 0 < K) (hC : 8*K ≤ L.C)
    (hjump : L.HasJump a d z i K)
    (hfast : 3*L.eps i ≤ |L.velocity d z i|)
    (hu : |L.velocity d z i| ≤ 2/(L.C:ℝ)) :
    Function.Injective (L.observed a d i (K:=K)) := by
  let X : Fin K → ℝ := L.path a d z i
  let E : Fin K → ℝ := L.loss a d i
  let V := |L.velocity d z i|
  have he := L.eps_pos i
  have herr (j : Fin K) : 0 ≤ E j ∧ E j ≤ L.eps i :=
    ⟨mul_nonneg (Int.fract_nonneg _) he.le,mul_le_of_le_one_left he.le (Int.fract_lt_one _).le⟩
  have hround (j : Fin K) : L.rounded (a+j.val*d) i = center (X j)-E j := L.ap_y a d _ i (z i)
  have hdom (j : Fin K) : 0 ≤ rho (center (X j)-E j) := by
    rw [←hround]
    exact center_rho _
  have hdiam (p q : Fin K) : |X p-X q| ≤ K*V := by
    rw [show |X p-X q| = _ from L.path_dist a d z i p q]
    exact mul_le_mul_of_nonneg_right (int_gap p q).1 (abs_nonneg _)
  have hsep (p q : Fin K) (hne : p ≠ q) : V ≤ |X p-X q| := by
    rw [show |X p-X q| = _ from L.path_dist a d z i p q]
    exact le_mul_of_one_le_left (abs_nonneg _) ((int_gap p q).2 hne)
  obtain ⟨hs,hfine⟩ := speed_bounds hK hC he hfast hu
  have hf : 2*L.eps i < V := by unfold V; linarith only [he,hfast]
  have hinj := jump_injective X E he L.posC (L.cover i) herr hdom hdiam hsep hs hf hfine hjump
  intro p q hpq
  apply hinj
  simpa only [observed,hround] using hpq

theorem slow_unique (hK : 0 < K) (hC : 8*K ≤ L.C)
    (hsize : ∀ i, 12*K*L.B < L.period i)
    (hnest : ∀ i k, i < k → ∃ m : ℕ, L.period k = (2*m:ℝ)*L.period i)
    (hu : ∀ i, |L.velocity d z i| ≤ 2/(L.C:ℝ))
    (hbad : ∀ i, ¬ Function.Injective (L.observed a d i (K:=K))) :
    {i | L.HasJump a d z i K}.Subsingleton := by
  apply slow_jumps_subsingleton L.period (fun i => L.path a d z i (K:=K)) a
    (3*K*L.B) L.pos_period (fun i => by linarith only [hsize i]) hnest
  intro i p q hpq r
  have hs : |L.velocity d z i| < 3*L.eps i :=
    lt_of_not_ge (fun h => hbad i (L.fast_jump a d z i hK hC ⟨p,q,hpq⟩ h (hu i)))
  unfold path
  rw [sub_add_eq_sub_sub,sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ ((K:ℝ)*(3*L.eps i))*L.period i := by
      apply mul_le_mul_of_nonneg_right _ (L.pos_period i).le
      exact mul_le_mul (by exact_mod_cast r.isLt.le) hs.le (abs_nonneg _) (Nat.cast_nonneg _)
    _ = 3*K*L.B := by rw [mul_left_comm (K:ℝ),←mul_assoc,mul_assoc, L.norm_eps]

end Layer
end MultiScale187
end

section
namespace MultiScale187.Scale

theorem large_room {s j : ℕ} (hs : 21 ≤ s) (hl : 12*j ≤ 16*s) :
    8*len j ≤ (active s hs).C ∧
    ∀ i, (12:ℝ)*len j*(active s hs).B < (active s hs).period i := by
  have hbig : 4+16*j ≤ len s := by have h1 := mesh_room hs; omega
  have h1 : 12*len j < 2^len s := by
    have hp := len_pos j
    have h' : 12*len j < 2^(4+16*j) := by
      rw [pow_add]
      change 12*len j < 16*len j
      omega
    exact h'.trans_le (Nat.pow_le_pow_right (by decide) hbig)
  constructor
  · change 8*len j ≤ 2^(1600*s)
    apply le_trans _ (Nat.pow_le_pow_right (by decide) (by omega : 4+16*j ≤ 1600*s))
    rw [pow_add]
    change 8*len j ≤ 16*len j
    omega
  · intro i
    have hr : (12:ℝ)*len j < 2^len s := by exact_mod_cast h1
    change (12:ℝ)*len j*2^len s < 2^(2*len s)*(2^powQ s)^(i.val+1)
    apply lt_of_lt_of_le _ (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))))
    rw [two_mul,pow_add]
    exact mul_lt_mul_of_pos_right hr (by positivity)

/-- Given a small simultaneous return on this layer, either a single
coordinate already separates all K positions, or that layer has at most
one jumping coordinate. All constants are instantiated. -/
theorem large_classify {j s h : ℕ} (hs : 21 ≤ s) (hl : 12*j ≤ 16*s)
    (hh : 0 < h) (hshort : h ≤ 2^(3*j)) (a d : ℝ)
    (hret : ∀ i, ∃ k : ℤ, |(h:ℝ)*(active s hs).slope i d-(k:ℝ)*grids s| ≤ 2) :
    (∃ i, Function.Injective ((active s hs).observed a d i (K:=len j))) ∨
    (∃ z : Fin (active s hs).D → ℤ,
      (∀ i, |(active s hs).velocity d z i| ≤ 2/((active s hs).C:ℝ)) ∧
      {i | (active s hs).HasJump a d z i (len j)}.Subsingleton) := by
  by_cases hc : ∃ i, Function.Injective ((active s hs).observed a d i (K:=len j))
  · exact Or.inl hc
  push Not at hc
  let L := active s hs
  choose z hz using fun i => large_lift hs hl hh hshort d i (hret i)
  have hC : (0:ℝ) < L.C := by exact_mod_cast L.posC
  have ht : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hu (i) : |L.velocity d z i| ≤ 2/(L.C:ℝ) := by
    apply (hz i).trans
    exact div_le_div_of_nonneg_left (by norm_num) hC (le_mul_of_one_le_left hC.le ht)
  obtain ⟨hr,hr'⟩ := large_room hs hl
  exact Or.inr ⟨z,hu,L.slow_unique a d z (len_pos j) hr hr' (nested hs) hu hc⟩

end MultiScale187.Scale
end

section
namespace MultiScale187

theorem cut_mono : Monotone cut := by
  intro x y h
  exact Int.floor_mono (add_le_add_left h _)

theorem cut_small {x y : ℝ} (h : |x-y| < 1) :
    cut x ≤ cut y + 1 ∧ cut y ≤ cut x + 1 := by
  have h1 : (cut x:ℝ) < (cut y:ℝ)+2 := by
    linarith only [(cut_interval x).1,(cut_interval y).2,(abs_sub_lt_iff.mp h).1]
  have h2 : (cut y:ℝ) < (cut x:ℝ)+2 := by
    linarith only [(cut_interval y).1,(cut_interval x).2,(abs_sub_lt_iff.mp h).2]
  have h1' : cut x < cut y + 2 := by exact_mod_cast h1
  have h2' : cut y < cut x + 2 := by exact_mod_cast h2
  omega

theorem cut_switch {x v : ℝ} {K : ℕ} (hs : (K:ℝ)*|v| < 1) :
    ∃ r : Fin (K+1), ∃ c : ℤ, ∀ j : Fin K,
      cut (x+(j.val:ℝ)*v) = if j.val < r.val then cut x else c := by
  let f (i : ℕ) := cut (x+(i:ℝ)*v)
  by_cases h : ∃ i : ℕ, i < K ∧ f i ≠ cut x
  · let l := Nat.find h
    have hl : l < K ∧ f l ≠ cut x := Nat.find_spec h
    refine ⟨⟨l,by omega⟩,f l,?_⟩
    intro j
    have small (k : ℕ) (hk : k < K) : f k ≤ cut x + 1 ∧ cut x ≤ f k + 1 := by
      apply cut_small
      rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) (abs_nonneg _)).trans_lt hs
    change f j.val = if j.val < l then cut x else f l
    split
    · rename_i hj
      exact by_contra (fun hne => Nat.find_min h hj ⟨j.isLt,hne⟩)
    · rename_i hj
      have h1 := small l hl.1
      have h2 := small j.val j.isLt
      have hle : (l:ℝ) ≤ j.val := by exact_mod_cast le_of_not_gt hj
      rcases le_total 0 v with hpos | hneg
      · have h0 : cut x ≤ f l := cut_mono (le_add_of_nonneg_right
          (mul_nonneg (Nat.cast_nonneg _) hpos))
        have h3 : f l ≤ f j.val := cut_mono (add_le_add_right
          (mul_le_mul_of_nonneg_right hle hpos) _)
        omega
      · have h0 : f l ≤ cut x := cut_mono (add_le_of_nonpos_right
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg))
        have h3 : f j.val ≤ f l := cut_mono (add_le_add_right
          (mul_le_mul_of_nonpos_right hle hneg) _)
        omega
  · refine ⟨⟨K,by omega⟩,cut x,?_⟩
    intro j
    rw [ite_self]
    exact by_contra (fun hne => h ⟨j.val,j.isLt,hne⟩)

namespace Layer
variable {K : ℕ} (L : Layer) (a d : ℝ) (z : Fin L.D → ℤ)

theorem shared_switch (hk : 0 < K) (hsize : 8*K ≤ L.C)
    (hu : ∀ i, |L.velocity d z i| ≤ 2/(L.C:ℝ))
    (hsub : {i | L.HasJump a d z i K}.Subsingleton) :
    ∃ r : Fin (K+1), ∃ c : Fin L.D → ℤ, ∀ i, ∀ j : Fin K,
      cut (L.path a d z i j) = if j.val < r.val then cut (a/L.period i) else c i := by
  have hf (i) (hi : ¬L.HasJump a d z i K) (j : Fin K) :
      cut (L.path a d z i j) = cut (a/L.period i) := by
    have he : cut (L.path a d z i j) = cut (L.path a d z i ⟨0,hk⟩) :=
      by_contra (fun hne => hi ⟨j,⟨0,hk⟩,hne⟩)
    simpa [path] using he
  by_cases h : ∃ i, L.HasJump a d z i K
  · obtain ⟨i,hi⟩ := h
    have hC : (0:ℝ) < L.C := by exact_mod_cast L.posC
    have h1 : (8:ℝ)*K ≤ L.C := by exact_mod_cast hsize
    have hsmall : (K:ℝ)*|L.velocity d z i| < 1 := by
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hu i) (Nat.cast_nonneg _))
      rw [← mul_div_assoc,div_lt_iff₀ hC]
      linarith only [h1,hC]
    obtain ⟨r,c,hc⟩ := cut_switch (x:=a/L.period i) hsmall
    refine ⟨r,fun t => if t=i then c else cut (a/L.period t),?_⟩
    intro t j
    by_cases he : t=i
    · subst t
      simpa only [ite_true,path] using hc j
    · have hn : ¬ L.HasJump a d z t K := fun ht => he (hsub ht hi)
      simp only [he,ite_false,ite_self]
      exact hf t hn j
  · refine ⟨⟨0,by omega⟩,fun i => cut (a/L.period i),?_⟩
    intro i j
    rw [ite_self]
    exact hf i (fun h' => h ⟨i,h'⟩) j

end Layer
end MultiScale187
end

section
namespace MultiScale187

theorem frac_ap (x y : ℝ) (j : ℕ) :
    Int.fract (x+j*y) = Int.fract x + j*Int.fract y -
      (⌊Int.fract x + j*Int.fract y⌋:ℝ) := by
  change _ = Int.fract (Int.fract x+j*Int.fract y)
  have h : Int.fract x + j*Int.fract y = x+j*y-((⌊x⌋+(j:ℤ)*⌊y⌋:ℤ):ℝ) := by
    unfold Int.fract
    push_cast
    ring
  rw [h, Int.fract_sub_intCast]

namespace Layer
variable {K : ℕ} (L : Layer) (a d : ℝ)

noncomputable def mask (j : Fin K) :=
  ⌊Int.fract (a/L.B) + (j.val:ℝ)*Int.fract (d/L.B)⌋

noncomputable def intercept (c : Fin L.D → ℤ) (i : Fin L.D) :=
  10*L.q*(a/L.period i - c i - Int.fract (a/L.B)*L.eps i)
noncomputable def drift (z : Fin L.D → ℤ) (i : Fin L.D) :=
  10*L.q*(L.velocity d z i - Int.fract (d/L.B)*L.eps i)
noncomputable def coeff (i : Fin L.D) := 10*L.q*L.eps i
noncomputable def cuts0 (i : Fin L.D) := cut (a/L.period i)

def Simple (K : ℕ) (r : Fin (K+1)) (z c : Fin L.D → ℤ) : Prop :=
  ∀ i, ∀ j : Fin K, cut (L.path a d z i j) =
    if j.val < r.val then L.cuts0 a i else c i

theorem decompose {r : Fin (K+1)} {z c : Fin L.D → ℤ} (hs : L.Simple a d K r z c)
    (i : Fin L.D) (j : Fin K) :
    10*L.q*L.rounded (a+j.val*d) i =
      (if j.val < r.val then L.intercept a (L.cuts0 a) i else L.intercept a c i) +
      (j.val:ℝ)*L.drift d z i + (L.mask a d j:ℝ)*L.coeff i := by
  rw [L.ap_y _ _ _ i (z i),add_div (a:ℝ) (j.val*d),mul_div_assoc,frac_ap]
  change 10*L.q*((L.path a d z i j - (cut (L.path a d z i j):ℝ)) -
      (Int.fract (a/L.B)+j.val*Int.fract (d/L.B)-(L.mask a d j:ℝ))*L.eps i) = _
  rw [hs i j]
  by_cases hj : j.val < r.val <;> simp only [hj,ite_true,ite_false,intercept,drift,coeff,path] <;> ring

theorem band_upper (R : ℕ) (hr : (L.D:ℝ)*(10*L.q)^2 < R) :
    (∑ i, (10*L.q*L.rounded a i)^2) < (R:ℝ) := by
  apply lt_of_le_of_lt _ hr
  calc
    _ ≤ ∑ _i : Fin L.D, (10*L.q)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have h : |L.rounded a i| ≤ 1/2 := sub_nonneg.mp (center_rho _)
      have h' : L.rounded a i ^ 2 ≤ 1 :=
        by simpa using (show |L.rounded a i|^2 ≤ (1:ℝ)^2 from
          pow_le_pow_left₀ (abs_nonneg _) (by linarith only [h]) 2)
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) h'
    _ = _ := by simp

end Layer
namespace Forms

variable {X : Type*}
theorem layer_band_cover (L : Layer) (K R : ℕ) (a d : X → ℝ)
    (hr : (L.D:ℝ)*(10*L.q)^2 < R)
    (hs : ∀ x, ∃ r z c, L.Simple (a x) (d x) K r z c) :
    Covered (fun x (j : Fin K) => L.bands (a x+j.val*d x))
      (((4*(K*K)+1)^2) * ((K+1)*((4*(K*R)+1)^12))) := by
  classical
  choose r z c hc using hs
  have hm := mask_cover K (fun x => a x/L.B) (fun x => d x/L.B)
  apply hm.split
  intro m
  let Y := {x : X // (L.mask (a x) (d x) (K:=K)) = m}
  have ht : Covered (fun y : Y => r y.val) (K+1) :=
    ⟨Finset.univ,by simp,fun _ => Finset.mem_univ _⟩
  apply ht.split
  intro t
  let Z := {y : Y // r y.val = t}
  let A (y : Z) := a y.val.val
  let D (y : Z) := d y.val.val
  let a0 (i : Fin L.D) (y : Z) := L.intercept (A y) (c y.val.val) i
  let a1 (i : Fin L.D) (y : Z) := L.intercept (A y) (L.cuts0 (A y)) i
  let b (i : Fin L.D) (y : Z) := L.drift (D y) (z y.val.val) i
  let e (i : Fin L.D) (_ : Z) := L.coeff i
  let F (j : Fin K) (y : Z) := ∑ i, (if decide (j.val < t.val)
    then (a1 i y+j.val*b i y+(m j:ℝ)*e i y)^2
    else (a0 i y+j.val*b i y+(m j:ℝ)*e i y)^2)
  have he (j : Fin K) (y : Z) :
      F j y = ∑ i, (10*L.q*L.rounded (A y+j.val*D y) i)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    have hd := L.decompose _ _ (hc y.val.val) i j
    have hT : r y.val.val = t := y.property
    have hM : (L.mask (a y.val.val) (d y.val.val) j) = m j := congrFun y.val.property j
    rw [hT,hM] at hd
    unfold A D
    rw [hd]
    by_cases h : j.val < t.val <;> simp [h,a1,a0,b,e,A,D]
  have hu (j : Fin K) (y : Z) : F j y < R := by
    rw [he]
    exact L.band_upper _ _ hr
  have hb := two_piece_cover (fun j : Fin K => (j.val:ℝ)) (fun j => (m j:ℝ))
    (fun j => decide (j.val < t.val)) a0 b e a1 b e R hu
  change Covered (fun y : Z => fun j : Fin K => L.bands (A y+j.val*D y))
    ((4*(K*R)+1)^12)
  have heq : (fun y : Z => fun j : Fin K => L.bands (A y+j.val*D y)) =
      fun y j => ⌊F j y⌋ := by
    funext y j
    rw [he]
    rfl
  rw [heq]
  rw [Fintype.card_fin] at hb
  exact hb

end Forms
end MultiScale187
end

section
namespace MultiScale187.Scale

def bandCap (s : ℕ) := dim s*(10*2^powQ s)^2+1

def bandBudget (j s : ℕ) :=
  ((4*(len j*len j)+1)^2) * ((len j+1)*((4*(len j*bandCap s)+1)^12))

def ShortAt (j s : ℕ) (hs : 21 ≤ s) (a d : ℝ) : Prop :=
  (∃ h : ℕ, 0 < h ∧ h ≤ 2^(3*j) ∧ ∀ i, ∃ k : ℤ,
    |(h:ℝ)*(active s hs).slope i d-(k:ℝ)*grids s| ≤ 2) ∧
    ∀ i, ¬ Function.Injective ((active s hs).observed a d i (K:=len j))

theorem short_simple {j s : ℕ} (hs : 21 ≤ s) (hl : 12*j ≤ 16*s) {a d : ℝ}
    (h : ShortAt j s hs a d) :
    ∃ r z c, (active s hs).Simple a d (len j) r z c := by
  obtain ⟨⟨h,hh,hshort,hret⟩,hno⟩ := h
  rcases large_classify hs hl hh hshort a d hret with ⟨i,hi⟩ | ⟨z,hu,hsub⟩
  · exact (hno i hi).elim
  obtain ⟨r,c,hc⟩ := (active s hs).shared_switch a d z (len_pos j) (large_room hs hl).1 hu hsub
  exact ⟨r,z,c,hc⟩

/-- The whole rounded band word on this large layer, through all admissible
short returns with no fast injection, admits an explicit finite cover. -/
theorem short_band_words {X : Type*} {j s : ℕ} (hs : 21 ≤ s) (hl : 12*j ≤ 16*s)
    (a d : X → ℝ) (h : ∀ x, ShortAt j s hs (a x) (d x)) :
    Covered (fun x (i : Fin (len j)) => (active s hs).bands (a x+i.val*d x))
      (bandBudget j s) := by
  have hr : ((active s hs).D:ℝ)*(10*(active s hs).q)^2 < (bandCap s:ℝ) := by
    change (dim s:ℝ)*(10*2^powQ s)^2 < (bandCap s:ℝ)
    unfold bandCap
    push_cast
    linarith
  exact Forms.layer_band_cover (active s hs) (len j) (bandCap s) a d hr
    (fun x => short_simple hs hl (h x))

end MultiScale187.Scale
end
