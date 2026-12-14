import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSwitchBins
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSwitchGrid

/-!
SPDX-License-Identifier: Apache-2.0

The full tuple of prime coordinates can be split after any subset.
The two products recover the tuple exactly, and every pair
occurs. This extends the coordinate transport of Goldbach-Proofs,
RefinedChenCount17693/DuetBinsBox.lean.
-/
noncomputable section
namespace WuChen.Cells
open Finset Dyadic2k.P3star
open ChenMass.Bins (height bin_bounds binStart binStep binEnd)
open WuChen.Switch (mulSet Grid Shape)
open scoped Classical

variable {j k N : ℕ}

abbrev Cut (j : ℕ) := Finset (Fin (j+3))

def lower (i : Cell j k N) (l : Fin (j+3)) := low k N (i.val l)
def upper (i : Cell j k N) (l : Fin (j+3)) := top k N l (i.val l)

def values (i : Cell j k N) (U : Cut j) : Finset ℕ :=
  (assignments k N i.val).image (fun u => ∏ l ∈ U, u l)

def sides (i : Cell j k N) (U : Cut j) :=
  values i U ×ˢ values i Uᶜ

def pair (U : Cut j) (v : Family j) :=
  (∏ l ∈ U, coords v l, ∏ l ∈ Uᶜ, coords v l)

theorem pair_prod (U : Cut j) (v : Family j) :
    (pair U v).1 * (pair U v).2 = prod v :=
  (prod_mul_prod_compl U (coords v)).trans (coords_prod v)

theorem pair_mem (i : Cell j k N) (U : Cut j) {v : Family j} (hv : v ∈ cube i) :
    pair U v ∈ sides i U := by
  have hu : coords v ∈ assignments k N i.val := Fintype.mem_piFinset.mpr (mem_cube.mp hv)
  exact mem_product.mpr ⟨mem_image.mpr ⟨_,hu,rfl⟩,mem_image.mpr ⟨_,hu,rfl⟩⟩

private theorem side_prime (i : Cell j k N) {u : Fin (j+3) → ℕ}
    (hu : u ∈ assignments k N i.val) (l : Fin (j+3)) : (u l).Prime :=
  (mem_side.mp (Fintype.mem_piFinset.mp hu l)).1

theorem prod_injective (i : Cell j k N) :
    Set.InjOn (prod (k := j)) (↑(cube i)) := by
  intro v hv w hw he
  apply coords_injective
  funext l
  have hp := (mem_side.mp (mem_cube.mp hv l)).1
  have hd : coords v l ∣ ∏ m, coords w m := by
    rw [coords_prod,← he,← coords_prod]
    exact dvd_prod_of_mem _ (mem_univ _)
  obtain ⟨m,_,hm⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  have ep := (Nat.prime_dvd_prime_iff_eq hp (mem_side.mp (mem_cube.mp hw m)).1).mp hm
  have em : l = m := by
    by_contra hn
    exact disjoint_left.mp (side_disjoint i hn) (mem_cube.mp hv l)
      (ep.symm ▸ mem_cube.mp hw m)
  exact em.symm ▸ ep

theorem pair_onto (i : Cell j k N) (U : Cut j) {t : ℕ × ℕ} (ht : t ∈ sides i U) :
    ∃ v ∈ cube i, pair U v = t := by
  obtain ⟨ht₁,ht₂⟩ := mem_product.mp ht
  obtain ⟨u,hu,eu⟩ := mem_image.mp ht₁
  obtain ⟨w,hw,ew⟩ := mem_image.mp ht₂
  let z := fun l => if l ∈ U then u l else w l
  have hz : z ∈ assignments k N i.val := by
    refine Fintype.mem_piFinset.mpr fun l => ?_
    unfold z
    split
    · exact Fintype.mem_piFinset.mp hu l
    · exact Fintype.mem_piFinset.mp hw l
  refine ⟨family z, mem_image.mpr ⟨z,hz,rfl⟩,?_⟩
  unfold pair
  rw [coords_family]
  exact Prod.ext ((prod_congr rfl fun l hl => ite_eq_left hl).trans eu)
    ((prod_congr rfl fun l hl => ite_eq_right (mem_compl.mp hl)).trans ew)

theorem sides_count (i : Cell j k N) (U : Cut j) (P : ℕ → Prop) [DecidablePred P] :
    ((sides i U).filter (fun t => P (t.1*t.2))).card =
      ((cube i).filter fun v => P (prod v)).card := by
  symm
  refine card_bij (fun v _ => pair U v) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv,hp⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨pair_mem i U hv, by rw [pair_prod]; exact hp⟩
  · intro v hv w hw he
    apply prod_injective i (mem_filter.mp hv).1 (mem_filter.mp hw).1
    rw [← pair_prod U v,← pair_prod U w,he]
  · intro t ht
    obtain ⟨ht,hp⟩ := mem_filter.mp ht
    obtain ⟨v,hv,rfl⟩ := pair_onto i U ht
    rw [pair_prod] at hp
    exact ⟨v,mem_filter.mpr ⟨hv,hp⟩,rfl⟩

private theorem values_insert (i : Cell j k N) (U : Cut j) (l : Fin (j+3)) (hl : l ∉ U) :
    values i (insert l U) = mulSet (values i U) (side k N l (i.val l)) := by
  ext n
  constructor
  · intro hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
    exact mem_image.mpr ⟨(∏ m ∈ U, u m, u l),
      mem_product.mpr ⟨mem_image.mpr ⟨u,hu,rfl⟩, Fintype.mem_piFinset.mp hu l⟩,
      by rw [prod_insert hl,mul_comm (u l)]⟩
  · intro hn
    obtain ⟨⟨e,p⟩,hep,rfl⟩ := mem_image.mp hn
    obtain ⟨he,hp⟩ := mem_product.mp hep
    obtain ⟨u,hu,he⟩ := mem_image.mp he
    change (∏ m ∈ U, u m) = e at he
    let z := fun m => if m = l then p else u m
    refine mem_image.mpr ⟨z,Fintype.mem_piFinset.mpr ?_,?_⟩
    · intro m
      by_cases hm : m = l
      · subst m; simpa only [z,ite_true] using hp
      · simpa only [z,ite_eq_right hm] using Fintype.mem_piFinset.mp hu m
    · have hz : ∏ m ∈ U, z m = e := by
        refine (prod_congr rfl ?_).trans he
        exact fun m hm => ite_eq_right (fun he : m = l => hl (he ▸ hm))
      rw [prod_insert hl,hz,mul_comm (z l)]
      simp [z]

private theorem separate (i : Cell j k N) (U : Cut j) (l : Fin (j+3)) (hl : l ∉ U) :
    ∀ e ∈ values i U, ∀ p ∈ side k N l (i.val l), ¬ p ∣ e := by
  intro e he p hp hd
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  have hp' := (mem_side.mp hp).1
  obtain ⟨m,hm,hd⟩ := (Prime.dvd_finsetProd_iff hp'.prime _).mp hd
  have ep := (Nat.prime_dvd_prime_iff_eq hp' (side_prime i hu m)).mp hd
  have hne : l ≠ m := fun e => hl (e.symm ▸ hm)
  exact disjoint_left.mp (side_disjoint i hne) hp (ep.symm ▸ Fintype.mem_piFinset.mp hu m)

theorem one_bounds (h : ChenMass.Bins.Good k N) (i : Cell j k N) (l : Fin (j+3)) :
    2 ≤ lower i l ∧ lower i l ≤ upper i l ∧ upper i l ≤ 2^k ∧
      height k ^ (151/1000:ℝ) ≤ lower i l := by
  obtain ⟨v,_,_,hv⟩ := witness i
  have hv' := mem_Ioc.mp (mem_filter.mp (mem_cube.mp hv l)).1
  have hs := (bin_bounds (grid_mem i l)).1
  have hm := (mesh_bounds k).1
  have hd : (16 : ℕ) ≤ (k+1)^4 := by
    have h₀ : k ≠ 0 := by
      rintro rfl
      have := h.high
      simp at this
      have := h.large
      omega
    exact Nat.pow_le_pow_left (by omega : 2 ≤ k+1) 4
  refine ⟨?_,hv'.1.le.trans hv'.2,?_,h.size_lower (b := b) (by norm_num) (by norm_num)
    (by norm_num [b]) ?_⟩
  · unfold lower low
    omega
  · exact (min_le_left _ _).trans (bin_bounds (grid_mem i l)).2.2.le
  · refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (show ⌈(N:ℝ)^b⌉₊ ≤ lower i l + 1 by unfold lower low; omega)

theorem values_grid (h : ChenMass.Bins.Good k N) (i : Cell j k N) (U : Cut j) :
    Grid k U.card (values i U) (∏ l ∈ U, lower i l) (∏ l ∈ U, upper i l) := by
  induction U using Finset.induction_on with
  | empty =>
    have he : values i ∅ = {1} := by
      obtain ⟨v,_,_,hv⟩ := witness i
      have hn : (assignments k N i.val).Nonempty :=
        ⟨coords v,Fintype.mem_piFinset.mpr (mem_cube.mp hv)⟩
      simp only [values,prod_empty]
      exact image_const hn _
    rw [he,card_empty,prod_empty,prod_empty]
    exact Grid.nil
  | @insert l U hl ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := one_bounds h i l
    have hm := Real.rpow_le_rpow_of_exponent_le (h.none.le.trans h.height_ge)
      (by norm_num : (15/100:ℝ) ≤ 151/1000)
    rw [values_insert i U l hl,card_insert_of_notMem hl,prod_insert hl,prod_insert hl,
      mul_comm (lower i l),mul_comm (upper i l)]
    exact Grid.cons ih h₁ h₂ h₃ (hm.trans h₄) (separate i U l hl)

end WuChen.Cells
end

/-!
SPDX-License-Identifier: Apache-2.0

Modified from Goldbach-Proofs, WeakChenUnrestrictedComplementMass/ChenBinsVolume.
The relative error now bounds all six coordinates, including endpoint rounding.
The middle condition supplies a spare unit of N divided by the cubic denominator.
-/
noncomputable section
namespace WuChen.Cells
open Finset
open ChenMass.Bins (height R denom binStart binStep binEnd)
open scoped Classical

variable {j k N : ℕ}

def botProd (i : Cell j k N) (U : Cut j) := ∏ l ∈ U, lower i l
def topProd (i : Cell j k N) (U : Cut j) := ∏ l ∈ U, upper i l

theorem coords_bounds {i : Cell j k N} {v : Family j} (hv : v ∈ cube i) (l : Fin (j+3)) :
    lower i l < coords v l ∧ coords v l ≤ upper i l :=
  mem_Ioc.mp (mem_filter.mp (mem_cube.mp hv l)).1

theorem prod_bounds {i : Cell j k N} {v : Family j} (hv : v ∈ cube i) :
    botProd i univ ≤ prod v ∧ prod v ≤ topProd i univ := by
  rw [← coords_prod]
  exact ⟨prod_le_prod fun l _ => (coords_bounds hv l).1.le,
    prod_le_prod fun l _ => (coords_bounds hv l).2⟩

theorem coord_ratio (h : ChenMass.Bins.Good k N) (i : Cell j k N) (l : Fin (j+3)) :
    (upper i l:ℝ) ≤ (1+(63*(denom k:ℝ))⁻¹)*lower i l := by
  have hk : 126 ≤ k+1 := by
    have h₁ := ChenMass.Bins.Good.r_le k
    have h₂ : 126 ≤ (k:ℝ) + 1 := by linarith [h.rbig]
    exact_mod_cast h₂
  let r := i.val l
  let w := binStep (mesh k) r
  have ha : 126 * denom k ≤ 2^mesh k := by
    refine le_trans ?_ (mesh_bounds k).1
    rw [denom,show 4 = 3+1 by decide,pow_succ (k+1) 3,mul_comm ((k+1)^3)]
    exact Nat.mul_le_mul_right _ hk
  have hw : 126 * denom k * w ≤ binStart (mesh k) r := by
    refine (Nat.mul_le_mul_right w ha).trans ?_
    have hj := (mem_Ico.mp (mem_product.mp (grid_mem i l)).1).1
    unfold w
    rw [binStep,← pow_add,Nat.add_sub_of_le hj]
    exact Nat.le_add_right ..
  have h₀ := (one_bounds h i l).1
  have h₁ : binStart (mesh k) r ≤ lower i l + 1 := by unfold lower low r; omega
  have h₂ : 63 * denom k * w ≤ lower i l := by nlinarith only [hw,h₁,h₀]
  have hu : upper i l ≤ lower i l + w := by
    have he : upper i l ≤ binEnd (mesh k) r := min_le_left _ _
    unfold w
    unfold binEnd at he
    omega
  have hK := h.dpos
  have hm : (63*(denom k:ℝ)) * w ≤ lower i l := by exact_mod_cast h₂
  have hw' : (w:ℝ) ≤ (63*(denom k:ℝ))⁻¹ * lower i l := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le hm)
  rw [add_mul,one_mul]
  exact (Nat.cast_le.mpr hu).trans (by rw [Nat.cast_add]; exact add_le_add le_rfl hw')

private theorem sixth {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1+t)^6 ≤ 1+63*t := by
  have h (n : ℕ) (hn : 1 ≤ n) : t^n ≤ t :=
    (pow_le_pow_of_le_one ht ht' hn).trans_eq (pow_one _)
  linarith only [h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide)]

theorem product_ratio (h : ChenMass.Bins.Good k N) (hj : j ≤ 3)
    (i : Cell j k N) (U : Cut j) :
    (topProd i U:ℝ) ≤ (1+(denom k:ℝ)⁻¹)*botProd i U := by
  let t := (63*(denom k:ℝ))⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [h.den16])
  have hu : U.card ≤ 6 := by
    have := card_le_univ U
    rw [Fintype.card_fin] at this
    omega
  have H : (1+t)^U.card ≤ 1+(denom k:ℝ)⁻¹ := by
    refine (pow_le_pow_right₀ (by linarith : 1 ≤ 1+t) hu).trans ((sixth ht ht').trans_eq ?_)
    unfold t
    have := h.dpos
    field_simp
  unfold topProd botProd
  rw [Nat.cast_prod,Nat.cast_prod]
  calc
    _ ≤ ∏ l ∈ U, ((1+t)*(lower i l:ℝ)) :=
      prod_le_prod₀ (fun _ _ => by positivity) fun l _ => coord_ratio h i l
    _ = (1+t)^U.card * ∏ l ∈ U, (lower i l:ℝ) := by rw [prod_mul_distrib,prod_const]
    _ ≤ _ := mul_le_mul_of_nonneg_right H (by positivity)

theorem product_span (h : ChenMass.Bins.Good k N) (hj : j ≤ 3)
    (i : Cell j k N) (U : Cut j) : topProd i U ≤ 2*botProd i U := by
  have ht : 1+(denom k:ℝ)⁻¹ ≤ 2 := by
    have he := inv_le_one_of_one_le₀ (by linarith [h.den16] : 1 ≤ (denom k:ℝ))
    linarith
  have hb := (product_ratio h hj i U).trans (mul_le_mul_of_nonneg_right ht (by positivity))
  exact_mod_cast hb

theorem gap (h : ChenMass.Bins.Good k N) (hj : j ≤ 3) (i : Cell j k N) :
    topProd i univ < N ∧ (N:ℝ)^(19/100:ℝ) < ((N - topProd i univ : ℕ):ℝ) := by
  obtain ⟨v,hv,hm,hi⟩ := witness i
  have hv' : prod v < N := (mem_filter.mp hv).2.2.2.2.2.2.2.2.2
  have hm' : (prod v:ℝ)*denom k + 2*N ≤ (N:ℝ)*denom k := by exact_mod_cast hm.2
  have hK := h.dpos
  have ht := (product_ratio h hj i univ).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (prod_bounds hi).1) (by positivity))
  have h₁ : (topProd i univ:ℝ)*denom k ≤ (prod v:ℝ)*denom k + prod v := by
    refine (mul_le_mul_of_nonneg_right ht hK.le).trans_eq ?_
    field_simp
  have h₂ : (N:ℝ) / denom k ≤ (N:ℝ) - topProd i univ :=
    (div_le_iff₀ hK).mpr (by linarith only [hm',h₁,show (prod v:ℝ) < N by exact_mod_cast hv'])
  have ht' : topProd i univ < N := Nat.cast_lt.mp
    (sub_pos.mp ((div_pos h.npos hK).trans_le h₂))
  exact ⟨ht',by rw [Nat.cast_sub ht'.le]; exact h.gap_lower.trans_le h₂⟩

theorem thickness (h : ChenMass.Bins.Good k N) (hj : j ≤ 3) (i : Cell j k N) :
    height k ≤ 4*(botProd i univ:ℝ)*R k^6 := by
  obtain ⟨v,_,hm,hi⟩ := witness i
  have hp : prod v ≤ 2*botProd i univ := (prod_bounds hi).2.trans (product_span h hj i univ)
  have h₁ : N ≤ 2*botProd i univ*denom k :=
    hm.1.trans (Nat.mul_le_mul_right _ hp)
  have h₂ : (N:ℝ) ≤ 2*(botProd i univ:ℝ)*denom k := by exact_mod_cast h₁
  exact h.height_le.trans ((mul_le_mul_of_nonneg_left
    (h₂.trans (mul_le_mul_of_nonneg_left h.den_le (by positivity))) (by norm_num)).trans_eq (by ring))

end WuChen.Cells
end

/-!
SPDX-License-Identifier: Apache-2.0

All coordinates lie in disjoint prime intervals. An ordering measured
at one tuple in the cell therefore persists on the entire cell.
The lower endpoints are ordered in the same way.
-/
noncomputable section
namespace WuChen.Cells
open Finset
open ChenMass.Bins (height R)
open scoped Classical

variable {j k N : ℕ}

def ix (j : ℕ) := (0 : Fin (j+3))
def iy (j : ℕ) := (0 : Fin (j+2)).succ
def iz (j : ℕ) := (0 : Fin (j+1)).succ.succ
def iw (l : Fin j) := l.succ.succ.succ

@[simp] theorem coords_x (v : Family j) : coords v (ix j) = v.1 := by simp [coords,ix]
@[simp] theorem coords_y (v : Family j) : coords v (iy j) = v.2.1 := by simp [coords,iy]
@[simp] theorem coords_z (v : Family j) : coords v (iz j) = v.2.2.1 := by simp only [coords,iz,Fin.cons_succ,Fin.cons_zero]
@[simp] theorem coords_w (v : Family j) (l : Fin j) : coords v (iw l) = v.2.2.2 l :=
  by simp [coords,iw]

theorem lower_lt {i : Cell j k N} {v : Family j} (hv : v ∈ cube i)
    {l m : Fin (j+3)} (hl : coords v l < coords v m) : lower i l < lower i m := by
  have hne : l ≠ m := fun e => (ne_of_lt hl) (congrArg (coords v) e)
  by_contra! he
  have hp := mem_cube.mp hv l
  exact disjoint_left.mp (side_disjoint i hne) hp (mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨he.trans_lt (coords_bounds hv l).1,hl.le.trans (coords_bounds hv m).2⟩,(mem_side.mp hp).1⟩)

theorem coords_lt {i : Cell j k N} {v : Family j} (hv : v ∈ cube i)
    {l m : Fin (j+3)} (hl : lower i l < lower i m) : coords v l < coords v m := by
  have hne : l ≠ m := fun e => (ne_of_lt hl) (congrArg (lower i) e)
  by_contra! he
  have hp := mem_cube.mp hv m
  exact disjoint_left.mp (side_disjoint i hne) (mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨hl.trans (coords_bounds hv m).1,he.trans (coords_bounds hv l).2⟩,(mem_side.mp hp).1⟩) hp

theorem marks_lt (i : Cell j k N) :
    lower i (ix j) < lower i (iy j) ∧ lower i (iy j) < lower i (iz j) ∧
      ∀ l : Fin j, lower i (iy j) < lower i (iw l) := by
  obtain ⟨v,hv,_,hi⟩ := witness i
  obtain ⟨_,_,_,_,_,hxy,hyz,_,hw,_⟩ := mem_filter.mp hv
  exact ⟨lower_lt hi (by simpa using hxy),lower_lt hi (by simpa using hyz),
    fun l => lower_lt hi (by simpa using (hw l).2)⟩

theorem cube_subset (h : ChenMass.Bins.Good k N) (hj : j ≤ 3) (i : Cell j k N) :
    cube i ⊆ pool j N := by
  intro v hv
  have hp (l : Fin (j+3)) : (coords v l).Prime := (mem_side.mp (mem_cube.mp hv l)).1
  have ht (l : Fin (j+3)) : coords v l < N := (mem_side.mp (mem_cube.mp hv l)).2.2.2.1
  have hl := (mem_side.mp (mem_cube.mp hv (ix j))).2.2.1
  have hu := (mem_side.mp (mem_cube.mp hv (iz j))).2.2.2.2 (by simp only [iz,Fin.val_succ,Fin.val_zero]; omega)
  obtain ⟨h₁,h₂,h₃⟩ := marks_lt i
  refine mem_filter.mpr ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,(prod_bounds hv).2.trans_lt (gap h hj i).1⟩
  · simp only [mem_product,mem_range,Fintype.mem_piFinset]
    exact ⟨by simpa using ht (ix j),by simpa using ht (iy j),by simpa using ht (iz j),
      fun l => by simpa using ht (iw l)⟩
  · simpa using hp (ix j)
  · simpa using hp (iy j)
  · simpa using hp (iz j)
  · simpa using hl
  · simpa using coords_lt hv h₁
  · simpa using coords_lt hv h₂
  · simpa using hu
  · exact fun l => ⟨by simpa using hp (iw l),by simpa using coords_lt hv (h₃ l)⟩

theorem bot_pos (h : ChenMass.Bins.Good k N) (i : Cell j k N) (U : Cut j) :
    0 < botProd i U := prod_pos fun l _ => lt_of_lt_of_le (by decide) (one_bounds h i l).1

theorem bot_le_top (h : ChenMass.Bins.Good k N) (i : Cell j k N) (U : Cut j) :
    botProd i U ≤ topProd i U := prod_le_prod fun l _ => (one_bounds h i l).2.1

theorem bot_compl (i : Cell j k N) (U : Cut j) :
    botProd i U * botProd i Uᶜ = botProd i univ := prod_mul_prod_compl _ _

theorem top_compl (i : Cell j k N) (U : Cut j) :
    topProd i U * topProd i Uᶜ = topProd i univ := prod_mul_prod_compl _ _

def expo (i : Cell j k N) (l : Fin (j+3)) : ℝ := Real.log (lower i l) / R k

def weight (i : Cell j k N) (U : Cut j) : ℝ := Real.log (botProd i U) / R k

theorem expo_below (h : ChenMass.Bins.Good k N) (i : Cell j k N) (l : Fin (j+3)) :
    151/1000 ≤ expo i l := by
  rw [expo, le_div_iff₀ h.rpos]
  have hp := h.npos.trans_le h.height_ge
  simpa only [Real.log_rpow hp] using Real.log_le_log
    (Real.rpow_pos_of_pos hp _) (one_bounds h i l).2.2.2

theorem expo_above (h : ChenMass.Bins.Good k N) (i : Cell j k N) :
    expo i (iz j) ≤ 2445/10000 := by
  obtain ⟨v,_,_,hv⟩ := witness i
  have hu := (mem_side.mp (mem_cube.mp hv (iz j))).2.2.2.2 (by simp only [iz,Fin.val_succ,Fin.val_zero]; omega)
  have hl := (coords_bounds hv (iz j)).1
  have hd := (one_bounds h i (iz j)).1
  have hp : 0 < (lower i (iz j):ℝ) := by exact_mod_cast (show 0 < lower i (iz j) by omega)
  have hh := h.npos.trans_le h.height_ge
  change expo i (iz j) ≤ a
  rw [expo,div_le_iff₀ h.rpos,← Real.log_rpow hh]
  exact Real.log_le_log hp (((Nat.cast_lt.mpr hl).trans hu).le.trans
    (Real.rpow_le_rpow h.npos.le h.height_ge (by norm_num [a])))

theorem expo_mono (h : ChenMass.Bins.Good k N) {i : Cell j k N} {l m : Fin (j+3)}
    (hl : lower i l < lower i m) : expo i l ≤ expo i m := by
  have hd := (one_bounds h i l).1
  have hp : 0 < (lower i l:ℝ) := by exact_mod_cast (show 0 < lower i l by omega)
  exact div_le_div_of_nonneg_right (Real.log_le_log hp (Nat.cast_le.mpr hl.le)) h.rpos.le

theorem weight_sum (h : ChenMass.Bins.Good k N) (i : Cell j k N) (U : Cut j) :
    weight i U = ∑ l ∈ U, expo i l := by
  unfold weight botProd expo
  rw [Nat.cast_prod,Real.log_prod,Finset.sum_div]
  intro l _
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le (by decide) (one_bounds h i l).1))

theorem weight_total (h : ChenMass.Bins.Good k N) (hj : j ≤ 3) (i : Cell j k N)
    (U : Cut j) : 9999/10000 ≤ weight i U + weight i Uᶜ := by
  rw [weight_sum h,weight_sum h,sum_add_sum_compl,← weight_sum h,weight,le_div_iff₀ h.rpos]
  have hp := h.npos.trans_le h.height_ge
  have he : height k ^ (9999/10000:ℝ) ≤ (botProd i univ:ℝ) := by
    have ha : 4 * R k^6 ≤ height k ^ (1/10000:ℝ) := by
      exact (show 4 * R k^6 ≤ (N:ℝ)^(1/10000:ℝ) by linarith [h.room,pow_nonneg h.rpos.le 6]).trans
        (Real.rpow_le_rpow h.npos.le h.height_ge (by norm_num))
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp (1/10000:ℝ))
    rw [← Real.rpow_add hp,show (9999/10000:ℝ)+1/10000 = 1 by norm_num,Real.rpow_one]
    refine (thickness h hj i).trans ?_
    exact (show 4*(botProd i univ:ℝ)*R k^6 = (botProd i univ:ℝ)*(4*R k^6) by ring).trans_le
      (mul_le_mul_of_nonneg_left ha (by positivity))
  simpa only [Real.log_rpow hp] using Real.log_le_log (Real.rpow_pos_of_pos hp _) he

end WuChen.Cells
end

/-!
SPDX-License-Identifier: Apache-2.0

The cut uses only marked coordinates. First try the first two marks.
In the more expensive window switch to the last pair if it clears
the window. If neither pair reaches the minimum take all three.
-/
noncomputable section
namespace WuChen.Cells
open Finset
open ChenMass.Bins (height R)
open scoped Classical

variable {j k N : ℕ}

def Fits (x y z t : ℝ) : Prop :=
  333/1000 ≤ t ∧ t ≤ 4995/10000 ∧
    (4348/10000 ≤ t ∧ t < 448/1000 → 4348/10000 ≤ x+y ∧ y+z < 448/1000)

theorem fits_some {x y z : ℝ} (hx : 151/1000 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : z ≤ 2445/10000) : Fits x y z (x+y) ∨ Fits x y z (y+z) ∨ Fits x y z (x+y+z) := by
  by_cases h : 333/1000 ≤ x+y
  · by_cases hb : 448/1000 ≤ y+z
    · exact Or.inr (Or.inl ⟨by linarith,by linarith,fun t => False.elim (t.2.not_ge hb)⟩)
    · exact Or.inl ⟨h,by linarith,fun t => ⟨t.1,lt_of_not_ge hb⟩⟩
  · by_cases ha : 333/1000 ≤ y+z
    · exact Or.inr (Or.inl ⟨ha,by linarith,fun t => by linarith [t.1]⟩)
    · exact Or.inr (Or.inr ⟨by linarith,by linarith,fun t => by linarith [t.2]⟩)

def Selected (i : Cell j k N) (U : Cut j) : Prop :=
  2 ≤ U.card ∧ U.card ≤ 3 ∧
    Fits (expo i (ix j)) (expo i (iy j)) (expo i (iz j)) (weight i U)

theorem selection (h : ChenMass.Bins.Good k N) (i : Cell j k N) :
    ∃ U, Selected i U := by
  obtain ⟨hx,hy,_⟩ := marks_lt i
  have hxy : ix j ≠ iy j := fun e => hx.ne (congrArg (lower i) e)
  have hyz : iy j ≠ iz j := fun e => hy.ne (congrArg (lower i) e)
  have hxz : ix j ≠ iz j := fun e => (hx.trans hy).ne (congrArg (lower i) e)
  rcases fits_some (expo_below h i (ix j)) (expo_mono h hx) (expo_mono h hy)
      (expo_above h i) with hxy'|hyz'|hxyz'
  · exact ⟨{ix j,iy j},by simp [hxy],by simp [hxy],by
      simpa only [weight_sum h, sum_pair hxy] using hxy'⟩
  · exact ⟨{iy j,iz j},by simp [hyz],by simp [hyz],by
      simpa only [weight_sum h, sum_pair hyz] using hyz'⟩
  · refine ⟨{ix j,iy j,iz j},by simp [hxy,hyz,hxz],by simp [hxy,hyz,hxz],?_⟩
    rw [weight_sum h,sum_insert (by simp [hxy,hxz]),sum_pair hyz,← add_assoc]
    exact hxyz'

def cut (h : ChenMass.Bins.Good k N) (i : Cell j k N) := Classical.choose (selection h i)

theorem selected (h : ChenMass.Bins.Good k N) (i : Cell j k N) : Selected i (cut h i) :=
  Classical.choose_spec (selection h i)

theorem cut_card (h : ChenMass.Bins.Good k N) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (i : Cell j k N) : 1 ≤ (cut h i)ᶜ.card ∧ (cut h i)ᶜ.card ≤ 4 := by
  obtain ⟨h₁,h₂,_⟩ := selected h i
  rw [card_compl,Fintype.card_fin]
  omega

theorem cut_weights (h : ChenMass.Bins.Good k N) (hj' : j ≤ 3) (i : Cell j k N) :
    333/1000 ≤ weight i (cut h i) ∧ weight i (cut h i) ≤ weight i (cut h i)ᶜ := by
  have h₁ := (selected h i).2.2
  exact ⟨h₁.1,by linarith only [h₁.2.1,weight_total h hj' i (cut h i)]⟩

theorem cut_le (h : ChenMass.Bins.Good k N) (hj' : j ≤ 3) (i : Cell j k N) :
    botProd i (cut h i) ≤ botProd i (cut h i)ᶜ := by
  have ht := (cut_weights h hj' i).2
  unfold weight at ht
  have hl := (div_le_div_iff_of_pos_right h.rpos).mp ht
  exact Nat.cast_le.mp ((Real.log_le_log_iff (by exact_mod_cast bot_pos h i (cut h i))
    (by exact_mod_cast bot_pos h i (cut h i)ᶜ)).mp hl)

theorem cut_size (h : ChenMass.Bins.Good k N) (hj' : j ≤ 3) (i : Cell j k N) :
    height k ^ (333/1000:ℝ) ≤ botProd i (cut h i) := by
  have ht := (cut_weights h hj' i).1
  rw [weight,le_div_iff₀ h.rpos] at ht
  have hp := h.npos.trans_le h.height_ge
  exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hp _) (by exact_mod_cast bot_pos h i (cut h i))).mp
    (by rw [Real.log_rpow hp]; exact ht)

theorem cut_two (h : ChenMass.Bins.Good k N) (hj' : j ≤ 3) (i : Cell j k N) :
    2 ≤ botProd i (cut h i) := by
  have hp : (2:ℝ) ≤ botProd i (cut h i) :=
    (show (2:ℝ) ≤ 4 by norm_num).trans
      ((h.fixed_slack (by norm_num : (1:ℝ)/10000 ≤ 333/1000)).trans
        ((Real.rpow_le_rpow h.npos.le h.height_ge (by norm_num)).trans (cut_size h hj' i)))
  exact_mod_cast hp

end WuChen.Cells
end

/-!
SPDX-License-Identifier: Apache-2.0

Build the two-sided analytic box from a labelled prime cell, preserving
both the number of tuples and the prime-complement filter. Modified from
Goldbach-Proofs, RefinedChenCount17693/DuetBinsBox.lean.
-/
noncomputable section
namespace WuChen.Cells
open Finset
open ChenMass.Bins (height R)
open scoped Classical

variable {j k N : ℕ}

theorem side_cap (h : ChenMass.Bins.Good k N) (hj' : j ≤ 3)
    (i : Cell j k N) (U : Cut j) : topProd i U ≤ 2^k := by
  have hp := (bot_pos h i Uᶜ).trans_le (bot_le_top h i Uᶜ)
  exact (Nat.le_mul_of_pos_right _ hp).trans
    ((top_compl i U).trans_le ((gap h hj' i).1.le.trans h.high.le))

def box (h : ChenMass.Bins.Good k N) (he : Even N) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (i : Cell j k N) : Switch.Box k N where
  D₂ := botProd i (cut h i)
  X₂ := topProd i (cut h i)
  D₃ := botProd i (cut h i)ᶜ
  X₃ := topProd i (cut h i)ᶜ
  Q₂ := values i (cut h i)
  Q₃ := values i (cut h i)ᶜ
  shape₂ := ⟨_,(by decide : 1 ≤ 2).trans (selected h i).1,
    (selected h i).2.1.trans (by decide),values_grid h i _⟩
  shape₃ := ⟨_,(cut_card h hj hj' i).1,(cut_card h hj hj' i).2,values_grid h i _⟩
  even := he
  lower := h.low
  upper := h.high.le
  lo₂ := cut_two h hj' i
  lo₃ := (cut_two h hj' i).trans (cut_le h hj' i)
  ord₂ := bot_le_top h _ _
  ord₃ := bot_le_top h _ _
  hi₂ := side_cap h hj' _ _
  hi₃ := side_cap h hj' _ _
  span₂ := product_span h hj' _ _
  span₃ := product_span h hj' _ _
  size₂ := cut_size h hj' i
  size₃ := (cut_size h hj' i).trans (Nat.cast_le.mpr (cut_le h hj' i))
  inside := (top_compl i (cut h i)).trans_lt (gap h hj' i).1
  gap := by rw [top_compl]; exact (gap h hj' i).2
  thick := by
    have hs := thickness h hj' i
    rw [← bot_compl i (cut h i),Nat.cast_mul,← mul_assoc] at hs
    exact hs

theorem card_pool (h : ChenMass.Bins.Good k N) (he : Even N) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (i : Cell j k N) : (box h he hj hj' i).pool.card = (cube i).card := by
  change (sides i (cut h i)).card = _
  simpa only [filter_true] using
    (sides_count i (cut h i) (fun _ => True))

theorem card_hits (h : ChenMass.Bins.Good k N) (he : Even N) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (i : Cell j k N) :
    (box h he hj hj' i).hits.card = ((cube i).filter fun v => (N - prod v).Prime).card :=
  sides_count i (cut h i) (fun m => (N-m).Prime)

theorem box_nu (h : ChenMass.Bins.Good k N) (he : Even N) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (i : Cell j k N) : (box h he hj hj' i).ν = weight i (cut h i) := by
  simp only [Switch.Box.ν,box,weight,min_eq_left (Nat.cast_le.mpr (cut_le h hj' i))]

end WuChen.Cells
end

/-!
SPDX-License-Identifier: Apache-2.0

The more expensive sieve level can occur only inside the prescribed
narrow four-prime pool. The estimates use the actual cell endpoints,
including the change from the ambient height to the target.
-/
noncomputable section
namespace WuChen.Cells
open Finset
open ChenMass.Bins (height R)
open scoped Classical

variable {j k N : ℕ}

private theorem low_of_expo (h : ChenMass.Bins.Good k N) {i : Cell j k N}
    {v : Family j} (hv : v ∈ cube i) {l : Fin (j+3)} {e : ℝ}
    (he : 0 ≤ e) (hl : e ≤ expo i l) : (N:ℝ)^e ≤ coords v l := by
  have hd := (one_bounds h i l).1
  have hp : 0 < (lower i l:ℝ) := by exact_mod_cast (show 0 < lower i l by omega)
  have hh := h.npos.trans_le h.height_ge
  refine (Real.rpow_le_rpow h.npos.le h.height_ge he).trans (le_trans ?_
    (Nat.cast_le.mpr (coords_bounds hv l).1.le))
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hh _) hp,Real.log_rpow hh]
  exact (le_div_iff₀ h.rpos).mp hl

private theorem upper_power (h : ChenMass.Bins.Good k N) {u : ℕ}
    {e t : ℝ} (hp : 0 < u) (ht : Real.log u / R k ≤ t) (ht' : t ≤ 1)
    (he : 1/10000 ≤ e-t) : 2*(u:ℝ) ≤ (N:ℝ)^e := by
  have hh := h.npos.trans_le h.height_ge
  have hu : (u:ℝ) ≤ height k ^ t := by
    rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hh _),Real.log_rpow hh]
    exact (div_le_iff₀ h.rpos).mp ht
  calc
    _ ≤ 4*(N:ℝ)^t := by linarith only [hu,h.height_pow ht']
    _ ≤ (N:ℝ)^(e-t)*(N:ℝ)^t := mul_le_mul_of_nonneg_right (h.fixed_slack he)
      (Real.rpow_nonneg h.npos.le _)
    _ = _ := by rw [← Real.rpow_add h.npos,sub_add_cancel]

private theorem high_of_expo (h : ChenMass.Bins.Good k N) (hj' : j ≤ 3) {i : Cell j k N}
    {v : Family j} (hv : v ∈ cube i) {l : Fin (j+3)} {e t : ℝ}
    (ht : expo i l ≤ t) (ht' : t ≤ 1) (he : 1/10000 ≤ e-t) : (coords v l:ℝ) ≤ (N:ℝ)^e := by
  have hs : upper i l ≤ 2*lower i l := by
    simpa only [topProd,botProd,prod_singleton] using product_span h hj' i {l}
  have hd := (one_bounds h i l).1
  refine le_trans ?_ (upper_power h (by omega : 0 < lower i l) ht ht' he)
  exact_mod_cast (coords_bounds hv l).2.trans hs

private theorem marks_high (h : ChenMass.Bins.Good k N) (hj' : j ≤ 3)
    {i : Cell j k N} {v : Family j} (hv : v ∈ cube i)
    (ht : expo i (ix j) + expo i (iy j) + expo i (iz j) ≤ 672/1000) :
    ((v.1*v.2.1*v.2.2.1:ℕ):ℝ) ≤ (N:ℝ)^(676/1000:ℝ) := by
  let U : Cut j := {ix j,iy j,iz j}
  obtain ⟨hx,hy,_⟩ := marks_lt i
  have hxy : ix j ≠ iy j := fun e => hx.ne (congrArg (lower i) e)
  have hyz : iy j ≠ iz j := fun e => hy.ne (congrArg (lower i) e)
  have hxz : ix j ≠ iz j := fun e => (hx.trans hy).ne (congrArg (lower i) e)
  have hn : ix j ∉ ({iy j,iz j} : Cut j) := by simp [hxy,hxz]
  have hw : weight i U ≤ 672/1000 := by
    rw [weight_sum h,show U = {ix j,iy j,iz j} by rfl,sum_insert hn,sum_pair hyz,← add_assoc]
    exact ht
  have hm : v.1*v.2.1*v.2.2.1 ≤ topProd i U := by
    have h₁ : v.1*v.2.1*v.2.2.1 = ∏ l ∈ U, coords v l := by
      unfold U
      rw [prod_insert hn,prod_pair hyz,coords_x,coords_y,coords_z,mul_assoc]
    rw [h₁]
    exact prod_le_prod fun l _ => (coords_bounds hv l).2
  refine le_trans ?_ (upper_power h (bot_pos h i U) hw (by norm_num) (by norm_num))
  exact_mod_cast hm.trans (product_span h hj' i U)

private theorem one_residual (h : ChenMass.Bins.Good k N) (hj : 1 ≤ j)
    {v : Family j} (hv : v ∈ pool j N) (hb : Belt N v.1 v.2.1 v.2.2.1) : j = 1 := by
  by_contra hn
  have hj' : 2 ≤ j := by omega
  obtain ⟨_,_,_,_,_,_,_,_,hw,hp⟩ := mem_filter.mp hv
  obtain ⟨hx,_,hy,_,hz,_,_⟩ := hb
  let c := (N:ℝ)^(216/1000:ℝ)
  have hc : 1 ≤ c := Real.one_le_rpow h.none.le (by norm_num)
  have hr : c^2 ≤ ((∏ l, v.2.2.2 l:ℕ):ℝ) := by
    rw [Nat.cast_prod]
    refine (pow_le_pow_right₀ hc hj').trans ?_
    have hc' : c^j = ∏ _l : Fin j, c := by rw [prod_const,card_univ,Fintype.card_fin]
    rw [hc']
    exact prod_le_prod₀ (fun _ _ => zero_le_one.trans hc)
      fun l _ => hy.trans (Nat.cast_le.mpr (hw l).2.le)
  have hp' : (v.1:ℝ)*v.2.1*v.2.2.1*((∏ l, v.2.2.2 l:ℕ):ℝ) < N := by exact_mod_cast hp
  apply hp'.not_ge
  calc
    (N:ℝ) ≤ (N:ℝ)^((209/1000:ℝ)+216/1000+216/1000+216/1000+216/1000) := by
      exact (Real.rpow_one _).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le h.none.le (by norm_num))
    _ = (N:ℝ)^(209/1000:ℝ)*c*c*c^2 := by
      simp only [Real.rpow_add h.npos,c,sq,mul_assoc]
    _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul hx hy (by positivity) (by positivity))
      hz (by positivity) (by positivity)) hr (by positivity) (by positivity)

theorem box_belt (h : ChenMass.Bins.Good k N) (he : Even N) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (i : Cell j k N) (hb : (box h he hj hj' i).belt) {v : Family j} (hv : v ∈ cube i) :
    j = 1 ∧ Belt N v.1 v.2.1 v.2.2.1 := by
  unfold Switch.Box.belt at hb
  rw [box_nu] at hb
  obtain ⟨hxy,hyz⟩ := (selected h i).2.2.2.2 hb
  have h₁ := expo_mono h (marks_lt i).1
  have h₂ := expo_mono h (marks_lt i).2.1
  have hex : expo i (ix j) ≤ 224/1000 := by linarith
  have hey : expo i (iy j) ≤ 224/1000 := by linarith
  have hez : expo i (iz j) ≤ 231/1000 := by linarith
  have hx : 209/1000 ≤ expo i (ix j) := by linarith
  have hy : 216/1000 ≤ expo i (iy j) := by linarith
  have hz : 216/1000 ≤ expo i (iz j) := hy.trans h₂
  have ht : Belt N v.1 v.2.1 v.2.2.1 := by
    unfold Belt
    rw [← coords_x v,← coords_y v,← coords_z v]
    refine ⟨low_of_expo h hv (by norm_num) hx,high_of_expo h hj' hv hex (by norm_num) (by norm_num),
      low_of_expo h hv (by norm_num) hy,high_of_expo h hj' hv hey (by norm_num) (by norm_num),
      low_of_expo h hv (by norm_num) hz,high_of_expo h hj' hv hez (by norm_num) (by norm_num),?_⟩
    rw [coords_x,coords_y,coords_z]
    exact marks_high h hj' hv (by linarith)
  exact ⟨one_residual h hj (cube_subset h hj' i hv) ht,ht⟩

end WuChen.Cells
end
