import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Displacement
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Mass
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Selection

section

/- Combining the unique tariff cells leaves one positive price for each
eligible set of primes and each marked interval. No disjointness across
different zones is required. -/
noncomputable section
namespace WangS3.Slices
open Finset Filter WangSieve Dyadic2k.RI WangS7.Poly
open WangS1 (bin)
open scoped Classical

variable {ι : Type} {z : Zone} {k N n j : ℕ} {η m : ℝ} {S : Finset ℕ}
  {F : Fee (n+1)} {P : Set (Vec (n+1))} {bound : ℝ}

def price (z : Zone) (P : ℝ) : ℝ :=
  4/(z.depth (lo P)-1/1000000) - (399/100)/(58250/100000-lo P) + 1/10^7

def due (z : Zone) (η : ℝ) (k N : ℕ) : ℝ :=
  ∑ i : Cell z, (fee z i).charge * rowMass (fee z i) η k N

theorem bill_eq [Fintype ι] (Z : ι → Zone) (η : ℝ) (k N : ℕ) :
    bill (fees Z) η k N = ∑ u, due (Z u) η k N := by
  rw [bill,Fintype.sum_sigma]
  rfl

def Majorant {n : ℕ} (z : Zone) (F : Fee (n+1)) (P : Set (Vec (n+1))) : Prop :=
  ∀ j < nGrid, ∀ x : Fin n → ℝ, Region z (b j) (List.ofFn x) →
    (∀ l, 0 < x l) → ∀ y : Vec (n+1), y 0 ∈ Set.Ioc (a j) (b j) →
      (∀ l : Fin n, x l - 1/10^7 ≤ y l.succ ∧ y l.succ ≤ x l) →
      Antitone (fun l : Fin n => y l.succ) →
      y ∈ P ∧ price z (b j + ∑ l, x l)/(b j * ∏ l, x l) ≤ F.cost y

theorem charge_price {i : Cell z} {w : ℝ} (h : slot w = i.val.val) :
    (fee z i).charge = price z w := by
  have he : left i = lo w := by rw [lo,h]; rfl
  simp only [Tariff.charge,fee,stopCut,bandCut,he,price]
  rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0),
    mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]

theorem price_nonneg (h : Region z m (desc k S)) :
    0 ≤ price z (m+(desc k S).sum) := by
  obtain ⟨i,hi⟩ := h.toRow
  rw [← charge_price hi.2]
  exact Tariff.charge_nonneg (fee_valid i)

theorem single_cell (z : Zone) (m : ℝ) (k : ℕ) (S : Finset ℕ) (r : ℝ) :
    (∑ i : Cell z, if (fee z i).row k m S then (fee z i).charge * r else 0) =
    if Region z m (desc k S) then price z (m+(desc k S).sum) * r else 0 := by
  by_cases h : Region z m (desc k S)
  · obtain ⟨i,hi⟩ := h.toRow
    rw [ite_eq_left h,sum_eq_single_of_mem i (mem_univ i),ite_eq_left hi,charge_price hi.2]
    intro i' _ hne
    exact ite_eq_right fun h' => hne (Subtype.ext (Fin.ext (h'.2.symm.trans hi.2)))
  rw [ite_eq_right h]
  exact sum_eq_zero fun i _ => ite_eq_right fun h' => h h'.1

def slabs (z : Zone) (η : ℝ) (k N j : ℕ) : Finset (Finset ℕ) :=
  (largeQ η N).powerset.filter (fun S => Region z (b j) (desc k S))

theorem due_sum (z : Zone) (η : ℝ) (k N : ℕ) :
    due z η k N = ∑ j ∈ range nGrid, ∑ S ∈ slabs z η k N j,
      price z (b j + (desc k S).sum) * markMass j N * ∏ p ∈ S, phiWeight p := by
  unfold due rowMass
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [slabs,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp only [mul_assoc]
  exact single_cell z (b j) k S _

end WangS3.Slices
end

end

section

/- A disjoint marked interval and the ordered prime atoms for each
term of the finite tariff sum. -/
noncomputable section
namespace WangS3.Slices
open Finset Filter WangSieve Dyadic2k.RI WangS7.Poly
open WangS1 (bin)
open scoped Classical

variable {ι : Type} {z : Zone} {k N n j : ℕ} {η m : ℝ} {S : Finset ℕ}
  {F : Fee (n+1)} {P : Set (Vec (n+1))} {bound : ℝ}

set_option maxRecDepth 16384 in
abbrev Atom := Σ _ : ℕ, Finset ℕ

set_option maxRecDepth 16384 in
def atoms (z : Zone) (η : ℝ) (k N : ℕ) : Finset Atom :=
  (range nGrid).sigma (slabs z η k N)

set_option maxRecDepth 16384 in
def components (n : ℕ) (i : Atom) : Fin n → ℕ :=
  if hc : i.2.card = n then descendingTuple i.2 hc else fun _ => 0

set_option maxRecDepth 16384 in
def atomPrice (z : Zone) (k : ℕ) (i : Atom) :=
  price z (b i.1 + (desc k i.2).sum)

variable {i : Atom}

set_option maxRecDepth 16384 in
theorem atom_mem (hi : i ∈ atoms z η k N) :
    i.1 < nGrid ∧ i.2 ⊆ largeQ η N ∧ Region z (b i.1) (desc k i.2) := by
  obtain ⟨hj,hs⟩ := mem_sigma.mp hi
  obtain ⟨hs,h⟩ := mem_filter.mp hs
  exact ⟨mem_range.mp hj,mem_powerset.mp hs,h⟩

set_option maxRecDepth 16384 in
theorem components_eq (hz : z.size = n) (hi : i ∈ atoms z η k N) :
    ∃ hc : i.2.card = n, components n i = descendingTuple i.2 hc := by
  have hc := (desc_length k i.2).symm.trans ((atom_mem hi).2.2.length.trans hz)
  exact ⟨hc,dite_eq_left hc⟩

set_option maxRecDepth 16384 in
theorem components_set (hz : z.size = n) (hi : i ∈ atoms z η k N) :
    univ.image (components n i) = i.2 := by
  obtain ⟨hc,he⟩ := components_eq hz hi
  rw [he,desc_set]

set_option maxRecDepth 16384 in
theorem components_anti (hz : z.size = n) (hi : i ∈ atoms z η k N) :
    StrictAnti (components n i) := by
  obtain ⟨hc,he⟩ := components_eq hz hi
  exact he.symm ▸ descending_tuple_anti _ hc

set_option maxRecDepth 16384 in
theorem components_desc (hz : z.size = n) (hi : i ∈ atoms z η k N) :
    desc k i.2 = List.ofFn (fun l => bin k (components n i l)) := by
  obtain ⟨hc,he⟩ := components_eq hz hi
  rw [desc_of hc,he,List.ofFn_eq_map]

set_option maxRecDepth 16384 in
theorem components_pool (hz : z.size = n) (hi : i ∈ atoms z η k N) (l : Fin n) :
    components n i l ∈ pool k N η := by
  have hp : components n i l ∈ i.2 := by
    have h := mem_image_of_mem (components n i) (mem_univ l)
    rwa [components_set hz hi] at h
  obtain ⟨_,hs,hr⟩ := atom_mem hi
  exact mem_filter.mpr ⟨hs hp,(by norm_num : (1:ℝ)/2000 ≤ 77/100000).trans
    (hr.small (desc_mem hp)).le⟩

set_option maxRecDepth 16384 in
theorem atom_injective (hz : z.size = n) :
    Set.InjOn (fun i => (i.1,components n i)) (↑(atoms z η k N)) := by
  rintro ⟨j,S⟩ hi ⟨j',S'⟩ hi' he
  obtain ⟨hj,hh⟩ := Prod.mk.inj he
  have hs := (components_set hz hi).symm.trans
    ((congrArg (fun f : Fin n → ℕ => univ.image f) hh).trans (components_set hz hi'))
  change S = S' at hs
  change j = j' at hj
  rw [hj,hs]

set_option maxRecDepth 16384 in
theorem due_atoms (hz : z.size = n) (η : ℝ) (k N : ℕ) :
    due z η k N = ∑ i ∈ atoms z η k N, atomPrice z k i * markMass i.1 N *
      ∏ l, phiWeight (components n i l) := by
  rw [due_sum,sum_sigma']
  apply sum_congr rfl
  intro i hi
  have he := prod_image (f:=phiWeight) (s:=univ) (components_anti hz hi).injective.injOn
  rw [components_set hz hi] at he
  rw [he]
  rfl

set_option maxRecDepth 16384 in
theorem mark_unique {j j' : ℕ} {y : ℝ}
    (hj : y ∈ Set.Ioc (a j) (b j)) (hj' : y ∈ Set.Ioc (a j') (b j')) : j = j' := by
  have hh {i r : ℕ} (h : i < r) : b i ≤ a r := by
    have h' : (i:ℝ)+1 ≤ r := by exact_mod_cast h
    unfold a b
    linarith only [h']
  exact le_antisymm (le_of_not_gt fun h => hj.1.not_ge (hj'.2.trans (hh h)))
    (le_of_not_gt fun h => hj'.1.not_ge (hj.2.trans (hh h)))

set_option maxRecDepth 16384 in
theorem mark_regular :
    ∀ᶠ N : ℕ in atTop, ∀ j ∈ range nGrid,
      0 ≤ a j ∧ a j < b j ∧ 0 ≤ markMass j N ∧
        markMass j N * b j ≤ 1002/1000 * (b j-a j) := by
  apply (eventually_all_finset _).mpr
  intro j hj
  obtain ⟨ha,hab,hb⟩ := interval_bounds (mem_range.mp hj)
  have hx : 0 < a j := by linarith
  have hy : 0 < b j := hx.trans hab
  filter_upwards [WangS4.mark_mass_le hx hab.le (by norm_num : (0:ℝ) < 1/10^8)] with N hN
  refine ⟨hx.le,hab,WangS4.Ordinary.mark_sum_nonneg _ _ _,?_⟩
  have step : b j - a j = 337/3276800 := by unfold b a; ring
  have hr : b j / a j ≤ 10012 / 10000 :=
    (div_le_iff₀ hx).mpr (by linarith only [ha,step])
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have hh : markMass j N ≤ (b j - a j)/a j + 1/10^8 := by
    rw [sub_div,div_self hx.ne']
    exact hN.trans (add_le_add_left hlog _)
  refine (mul_le_mul_of_nonneg_right hh hy.le).trans ?_
  rw [add_mul,div_mul_eq_mul_div, mul_div_assoc]
  linarith only [step,mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hab.le),hb]

end WangS3.Slices
end

end

section

/- Apply the disjoint-cell argument for a marked prime to the
cost attached to the original labels, before shifting into a cell. -/
noncomputable section
namespace WangS3.Slices
open Finset Filter WangSieve Dyadic2k.RI WangS7.Poly
open WangS1 (bin)
open scoped Classical

variable {ι : Type} {z : Zone} {k N n j : ℕ} {η m : ℝ} {S : Finset ℕ}
  {F : Fee (n+1)} {P : Set (Vec (n+1))} {bound : ℝ}

set_option maxRecDepth 16384 in
theorem due_le (hz : z.size = n) (hp : Majorant z F P) (hb : 0 ≤ bound)
    (hc : F.content P ≤ ENNReal.ofReal bound) (η : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 2^k ≤ 2*N → N ≤ 2^k →
      due z η k N ≤ 1002/1000 * bound := by
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp regular
  filter_upwards [eventually_ge_atTop ((2:ℕ)^k₀),mark_regular] with N hn hm k _ hu
  have hk : k₀ ≤ k := by
    by_contra! h
    exact (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) h).not_ge (hn.trans hu)
  have hr := hk₀ k hk N hu η
  have hpos : (0:ℝ) ≤ 1002/1000 := by norm_num
  rw [due_atoms hz]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hpos hb)).mp
  rw [ENNReal.ofReal_mul hpos]
  refine le_trans (Transfer.marked F P (atoms z η k N)
    (components n) (fun i => i.1) a b (fun j => markMass j N) (atomPrice z k)
    hr (atom_injective hz) (fun _ hi => components_anti hz hi)
    (fun _ hi => components_pool hz hi) (fun _ hi => price_nonneg (atom_mem hi).2.2)
    hpos (fun _ hi => hm _ (mem_range.mpr (atom_mem hi).1))
    (fun _ _ _ _ _ h h' => mark_unique h h') ?_) (by gcongr)
  intro i hi y hy hnear hord
  obtain ⟨hj,_,hregion⟩ := atom_mem hi
  rw [components_desc hz hi] at hregion
  have hx (l : Fin n) : 0 < bin k (components n i l) :=
    hr.slack.trans_lt (hr.bound _ (components_pool hz hi l)).1
  have h := hp _ hj _ hregion hx y hy (by rw [show (1:ℝ)/10^7 = 1/10000000 by norm_num]; exact hnear) hord
  unfold atomPrice
  rw [components_desc hz hi,List.sum_ofFn]
  exact h

end WangS3.Slices
end

end
