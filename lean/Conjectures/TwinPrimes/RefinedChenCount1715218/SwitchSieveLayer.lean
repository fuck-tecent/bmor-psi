import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchSieveRecipe
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchSieveCell
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchLayerGeometry

section PartSieveFamilyCell

open Filter Finset Real ChenSwitch ChenCore Dyadic2k.RI TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical

namespace ChenTriangle

noncomputable section

def PathFamily.Fits (F : PathFamily) (δ : ℝ) (X : ℕ) (w : PrimeTriple) : Prop :=
  ∀ j ∈ F.terms, ∀ x ∈ (F.row j).live,
    ∃ (lane : Fin 3) (L R S : Finset (Fin (F.row j).rank)),
      L ∪ (R ∪ S) = univ ∧ Disjoint L (R ∪ S) ∧ Disjoint R S ∧
      SieveColumns δ (exponent X (shortLane lane w).1)
        (∑ k ∈ L, exponent X (x k)) (∑ k ∈ R, exponent X (x k))
          (∑ k ∈ S, exponent X (x k))

theorem PathFamily.Fits.capacity {ρ margin δ u ε err : ℝ} {X U B R K : ℕ}
    {i w : PrimeTriple} {F : PathFamily} {P : Finset ℕ}
    (hf : F.Fits δ X w) (hv : F.Valid X R K P) (hp : ∀ p ∈ P, 0 < p)
    (hX : 1 < (X:ℝ)) (hρ : 1 < ρ) (hw : w ∈ geoBox ρ i)
    (hi₁ : i.1 < i.2.1) (hi₂ : i.2.1 < i.2.2)
    (htest : CellColumnTest ρ margin u B X i w err)
    (hε : 0 ≤ ε) (hmargin : margin+8*ε ≤ δ)
    (hU : (U:ℝ) ≤ (X:ℝ)^(ε/2)) (h₂ : (2:ℝ)^R ≤ (X:ℝ)^(ε/2)) :
    ∀ j ∈ F.terms, ∀ x ∈ (F.row j).live,
      TupleCapacity (boxDisc (geoPrimes ρ i.1) (geoLong ρ i)) U B ((X:ℝ)^u) err x := by
  intro j hj x hx
  obtain ⟨lane,L,A,C,hL,hA,hC,hfit⟩ := hf j hj x hx
  have hx₀ (k : Fin (F.row j).rank) : 0 < x k :=
    hp _ (hv.primes _ hj k (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 k))
  exact SieveColumns.tupleCapacity lane hX hρ hw hi₁ hi₂ htest hx₀ hε hmargin hU
    ((pow_le_pow_right₀ (by norm_num) (hv.rank _ hj)).trans h₂) hL hA hC hfit

/-- The geometric source box contains three primes larger than every
active sieve prime, uniformly as far as the exponent 0.28. -/
theorem eventually_source_room {ρ : ℝ} (hρ : 1 < ρ) :
    ∀ᶠ X : ℕ in atTop, ∀ {cell : AngleCell} {i w : PrimeTriple} {z : ℝ},
      w ∈ geoBox ρ i → InWindow X 0 w → HasAngle cell X w → z ≤ (X:ℝ)^(28/100:ℝ) →
      let I := geoPrimes ρ i.1
      let J := geoLong ρ i
      (∀ a ∈ I, ∀ b ∈ J, 2 < a*b ∧ ∀ p ∈ siftPrimes 2 1 z, p < a*b-2) ∧
      ∀ p ∈ siftPrimes 2 1 z, boxAllowed (I ∪ J) p := by
  filter_upwards [geo_exponent_bounds hρ (by norm_num : (0:ℝ)<1/200),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with X h hX
  intro cell i w z hw hwin ha hz I J
  change 1 < (X:ℝ) at hX
  have hlow (a : ℕ) (hp : a.Prime) (hb : 2/7-1/200 ≤ exponent X a) : z ≤ (a:ℝ) := by
    have hh : (28/100:ℝ) ≤ Real.log a / Real.log X := by
      change (28/100:ℝ) ≤ exponent X a
      linarith
    refine hz.trans ?_
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hX),← Real.exp_log (Nat.cast_pos.mpr hp.pos)]
    exact Real.exp_le_exp.mpr (by simpa only [mul_comm] using (le_div_iff₀ (Real.log_pos hX)).mp hh)
  have htr (y : PrimeTriple) (hy : y ∈ geoBox ρ i) :
      (y.1.Prime ∧ z ≤ (y.1:ℝ)) ∧ (y.2.1.Prime ∧ z ≤ (y.2.1:ℝ)) ∧
        y.2.2.Prime ∧ z ≤ (y.2.2:ℝ) := by
    obtain ⟨hb₁,hb₂,hb₃⟩ := h cell i w y hw hwin ha hy
    obtain ⟨h₁,h₂⟩ := mem_product.mp hy
    obtain ⟨h₂,h₃⟩ := mem_product.mp h₂
    have hp₁ := ((mem_geoPrimes hρ).mp h₁).1
    have hp₂ := ((mem_geoPrimes hρ).mp h₂).1
    have hp₃ := ((mem_geoPrimes hρ).mp h₃).1
    exact ⟨⟨hp₁,hlow _ hp₁ hb₁.1⟩,⟨hp₂,hlow _ hp₂ hb₂.1⟩,hp₃,hlow _ hp₃ hb₃.1⟩
  constructor
  · intro a ha b hb
    obtain ⟨y,hy,he⟩ := mem_image.mp hb
    obtain ⟨⟨ha',haz⟩,⟨hb',_⟩,hc',_⟩ := htr (a,y) (mem_product.mpr ⟨ha,hy⟩)
    have ha₀ : 2 ≤ a := ha'.two_le
    have hb₀ : 2*2 ≤ b := he ▸ Nat.mul_le_mul hb'.two_le hc'.two_le
    have hh := Nat.mul_le_mul_left a hb₀
    refine ⟨by omega,fun p hp => ?_⟩
    have hh' : p < a := by exact_mod_cast (Boundary.siftPrimes_spec hp).2.trans_le haz
    omega
  · intro p hp
    rw [boxAllowed_geo hw]
    intro y hy
    obtain ⟨h₁,h₂,h₃⟩ := htr y hy
    have hc (a : ℕ) (h : a.Prime ∧ z ≤ (a:ℝ)) : Nat.Coprime a p := by
      have hpa : p < a := by exact_mod_cast (Boundary.siftPrimes_spec hp).2.trans_le h.2
      exact h.1.coprime_iff_not_dvd.mpr fun hd =>
        hpa.not_ge (Nat.le_of_dvd (lt_trans (by norm_num) (Boundary.siftPrimes_spec hp).1) hd)
    exact Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
      ⟨hc _ h₁,hc _ h₂⟩,hc _ h₃⟩

theorem geo_card_eq {ρ : ℝ} {i : PrimeTriple} (hρ : 1 < ρ) (h₂ : i.2.1 < i.2.2) :
    (geoPrimes ρ i.1 ×ˢ geoLong ρ i).card = (geoBox ρ i).card := by
  simpa using geo_rect_card hρ h₂.ne (fun _ => True)

theorem geo_selected_eq {ρ : ℝ} {i : PrimeTriple} (hρ : 1 < ρ) (h₂ : i.2.1 < i.2.2) :
    ((geoPrimes ρ i.1 ×ˢ geoLong ρ i).filter (fun y => (y.1*y.2-2).Prime)).card =
      (geoSelected ρ i).card :=
  geo_rect_card hρ h₂.ne (fun n => (n-2).Prime)

end

end ChenTriangle

end PartSieveFamilyCell

section PartSieveRecipeGeometry

open Finset BuchstabSwitching ChenSwitch
open scoped Classical

namespace ChenTriangle

noncomputable section

namespace PathFamily

def Occurs (F : PathFamily) (A : ℕ) (P : Finset ℕ) (xs : List ℕ) : Prop :=
  ∃ j ∈ F.terms, ∃ x ∈ (F.row j).liveAt A P, List.ofFn x = xs

variable {A : ℕ} {P Q : Finset ℕ} {xs : List ℕ} {D : Option ℕ} {F G : PathFamily}

theorem Occurs.unit {b : Bool} (h : (PathFamily.unit b).Occurs A P xs) :
    b = true ∧ xs = [] := by
  obtain ⟨j,hj,x,_,rfl⟩ := h
  cases b
  · exact (notMem_empty _ hj).elim
  · exact ⟨rfl,List.ofFn_zero⟩

theorem Occurs.add (h : (F.add G).Occurs A P xs) :
    F.Occurs A P xs ∨ G.Occurs A P xs := by
  obtain ⟨j,hj,hx⟩ := h
  cases j with
  | inl j => exact Or.inl ⟨j,inl_mem_disjSum.mp hj,hx⟩
  | inr j => exact Or.inr ⟨j,inr_mem_disjSum.mp hj,hx⟩

theorem Occurs.join {ι : Type} [Fintype ι] {L : ι → PathFamily}
    (h : (PathFamily.join L).Occurs A P xs) : ∃ i, (L i).Occurs A P xs := by
  obtain ⟨⟨i,j⟩,hj,hx⟩ := h
  exact ⟨i,j,(mem_sigma.mp hj).2,hx⟩

theorem Occurs.attach (h : (PathFamily.attach Q D F).Occurs A P xs) :
    ∃ (p : ℕ) (ys : List ℕ), xs = p::ys ∧ p ∈ Q ∧ p ∈ P ∧ guardPass A p D ∧
      F.Occurs (A*p) (P.filter (· < p)) ys := by
  obtain ⟨j,hj,x,hx,rfl⟩ := h
  change Fin ((F.row j).rank+1) → ℕ at x
  have hm := (SievePath.mem_prepend_at (F.row j) Q D A P (x 0) (Fin.tail x)).mp
    (by rw [Fin.cons_self_tail]; exact hx)
  exact ⟨x 0,List.ofFn (Fin.tail x),List.ofFn_succ,hm.1,hm.2.1,hm.2.2.1,j,hj,
    Fin.tail x,hm.2.2.2,rfl⟩

theorem Occurs.leaf {K D : ℕ} {b : Bool} (h : (PathFamily.leaf K b D Q).Occurs A P xs) :
    (∀ p ∈ xs, p ∈ Q) ∧ riCond b D A xs := by
  induction K generalizing A P xs b with
  | zero =>
    rw [PathFamily.leaf] at h
    rw [h.unit.2]
    simp [riCond]
  | succ k ih =>
    rw [PathFamily.leaf] at h
    rcases h.add with h|h
    · rw [h.unit.2]
      simp [riCond]
    obtain ⟨p,ys,rfl,hq,_,hg,ht⟩ := h.attach
    obtain ⟨hm,hr⟩ := ih ht
    refine ⟨by simpa using And.intro hq hm,?_⟩
    rw [Nat.cast_mul] at hr
    cases b
    · exact hr
    · rw [riCond,ite_eq_left rfl]
      exact ⟨by exact_mod_cast ((guardPass_some _ _ _).mp hg),hr⟩

end PathFamily

namespace SieveRecipe

/-- The support test of a single branch. Its inputs are the actual
primes, before conversion to exponents for the packing step. -/
def Accepts : SieveRecipe → ℕ → Bool → List ℕ → Prop
  | .endBranch, _, b, xs => b = true ∧ xs = []
  | .leaf D, A, b, xs => riCond b D A xs
  | .step cut seed _ key guard child, A, b, xs =>
      ((∀ p ∈ xs, p < cut) ∧ riCond b seed A xs) ∨
      ∃ p ys, xs = p::ys ∧ cut ≤ p ∧ guardPass A p (gate b (guard (key p))) ∧
        (child (key p)).Accepts (A*p) (!b) ys

theorem compile_accepts {T : SieveRecipe} {K A : ℕ} {b : Bool} {Q P : Finset ℕ}
    {xs : List ℕ} (h : (T.compile K b Q).Occurs A P xs) :
    T.Accepts A b xs := by
  induction T generalizing A b P xs with
  | endBranch => exact h.unit
  | leaf D =>
    rw [compile] at h
    exact h.leaf.2
  | step cut seed k key guard child ih =>
    rw [compile] at h
    rw [Accepts]
    rcases h.add with h|h
    · exact Or.inl ⟨fun p hp => (mem_filter.mp (h.leaf.1 p hp)).2,h.leaf.2⟩
    obtain ⟨i,h⟩ := h.join
    obtain ⟨p,ys,he,hb,_,hg,ht⟩ := h.attach
    obtain ⟨_,hcut,rfl⟩ := mem_filter.mp hb
    exact Or.inr ⟨p,ys,he,hcut,hg,ih (key p) ht⟩

def Packs (T : SieveRecipe) (δ : ℝ) (X : ℕ) (w : PrimeTriple) (P : Finset ℕ) : Prop :=
  ∀ xs : List ℕ, (∀ p ∈ xs, p ∈ P) → xs.Pairwise (· > ·) → T.Accepts 1 true xs →
    ∃ (lane : Fin 3) (a b c : List ℝ), (xs.map (exponent X)).Perm (a++b++c) ∧
      SieveColumns δ (exponent X (shortLane lane w).1) a.sum b.sum c.sum

theorem Packs.fits {T : SieveRecipe} {δ : ℝ} {X : ℕ} {w : PrimeTriple} {P : Finset ℕ}
    (h : T.Packs δ X w P) (hl : Levels X T) (K : ℕ) :
    (T.compile K true P).Fits δ X w := by
  have hv := compile_valid hl K true P
  intro j hj x hx
  have hm : ∀ i, x i ∈ P :=
    fun i => hv.primes _ hj i (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)
  have ho : (T.compile K true P).Occurs 1 P (List.ofFn x) :=
    ⟨j,hj,x,by rw [SievePath.liveAt_one _ (hv.primes _ hj)]; exact hx,rfl⟩
  obtain ⟨lane,a,b,c,hp,hs⟩ := h (List.ofFn x) (List.forall_mem_ofFn_iff.mpr hm)
    (List.pairwise_ofFn.mpr (mem_filter.mp hx).2.1) (compile_accepts ho)
  rw [List.map_ofFn] at hp
  obtain ⟨L,R,S,h₁,h₂,h₃,hq,hr,hs'⟩ := list_perm_fin_partition hp
  rw [← hq,← hr,← hs'] at hs
  exact ⟨lane,L,R,S,h₁,h₂,h₃,hs⟩

end SieveRecipe

end

end ChenTriangle

end PartSieveRecipeGeometry

section PartSieveRosserTail

open Finset Real BuchstabSwitching ChenSwitch
open scoped Classical

namespace ChenTriangle

/-- Integer rounding is exact for every Rosser test, including all later
tests after multiplying by primes in the path. -/
theorem rosser_ceil (b : Bool) (D : ℝ) (A : ℕ) (xs : List ℕ) :
    riCond b ⌈D⌉₊ A xs ↔ riCond b D A xs := by
  induction xs generalizing b A with
  | nil => simp [riCond]
  | cons p xs ih =>
    have hc : (A:ℝ)*(p:ℝ)^3 < (⌈D⌉₊:ℝ) ↔ (A:ℝ)*(p:ℝ)^3 < D := by
      rw [← Nat.cast_pow,← Nat.cast_mul,Nat.cast_lt,Nat.lt_ceil]
    cases b <;> simp only [riCond,Bool.false_eq_true,↓reduceIte,hc]
    · simpa only [Nat.cast_mul] using ih true (A*p)
    · exact and_congr_right fun _ => by simpa only [Nat.cast_mul] using ih false (A*p)

theorem rosser_base_ceil (b : Bool) (D : ℝ) {A : ℕ} (hA : 0 < A)
    (P : Finset ℕ) (g : ℕ → ℝ) :
    SieveTree.base b g ((⌈D⌉₊:ℝ)/A) P = SieveTree.base b g (D/A) P := by
  have hc (c : Bool) (S : Finset ℕ) :
      riCond c ((⌈D⌉₊:ℝ)/A) 1 (descPrimes S) ↔ riCond c (D/A) 1 (descPrimes S) := by
    rw [← riCond_mul _ _ _ _ (Nat.cast_pos.mpr hA),← riCond_mul _ D _ _ (Nat.cast_pos.mpr hA),
      mul_one,rosser_ceil]
  cases b <;> simp only [SieveTree.base,Bool.false_eq_true,↓reduceIte,WPlus,WMinus]
  · exact sum_congr (filter_congr fun S _ => hc false S) (fun _ _ => rfl)
  · exact sum_congr (filter_congr fun S _ => hc true S) (fun _ _ => rfl)

theorem sieve_exponent_mul {X A p : ℕ} (ha : 0 < A) (hp : 0 < p) :
    exponent X (A*p) = exponent X A + exponent X p := by
  rw [exponent,exponent,exponent,Nat.cast_mul,
    Real.log_mul (Nat.cast_pos.mpr ha).ne' (Nat.cast_pos.mpr hp).ne',add_div]

theorem sieve_exponent_lt {X A : ℕ} {L : ℝ} (hX : 1 < (X:ℝ)) (ha : 0 < A) :
    exponent X A < L ↔ (A:ℝ) < (X:ℝ)^L := by
  rw [exponent,div_lt_iff₀ (Real.log_pos hX),mul_comm L,Real.rpow_def_of_pos (zero_lt_one.trans hX),
    ← Real.log_lt_log_iff (Nat.cast_pos.mpr ha) (Real.exp_pos _),Real.log_exp]

theorem sieve_guard_exp {X A p : ℕ} {L : ℝ} (hX : 1 < (X:ℝ)) (ha : 0 < A) (hp : 0 < p) :
    guardPass A p (some ⌈(X:ℝ)^L⌉₊) ↔ exponent X A + 3*exponent X p < L := by
  have he : exponent X (p^3) = 3 * exponent X p := by
    rw [exponent,exponent,Nat.cast_pow,Real.log_pow]
    push_cast
    ring
  rw [guardPass_some,Nat.lt_ceil,← sieve_exponent_lt hX (Nat.mul_pos ha (pow_pos hp 3)),
    sieve_exponent_mul ha (pow_pos hp 3),he]

theorem sieve_exponent_mono {X p q : ℕ} (hX : 1 < (X:ℝ)) (hp : 0 < p) (h : p ≤ q) :
    exponent X p ≤ exponent X q :=
  div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr h))
    (Real.log_pos hX).le

theorem sieve_exponent_nonneg {X p : ℕ} (hX : 1 < (X:ℝ)) :
    0 ≤ exponent X p :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos hX).le

/-- Every upper leaf has the square bounds for placement. For a lower
leaf the first square bound is supplied by the preceding cubic guard. -/
theorem rosser_tail_bounds {X A : ℕ} {L : ℝ} {b : Bool} {xs : List ℕ}
    (hX : 1 < (X:ℝ)) (hA : 0 < A) (hpos : ∀ p ∈ xs, 0 < p)
    (hs : xs.Pairwise (· > ·)) (h : riCond b ⌈(X:ℝ)^L⌉₊ A xs)
    (hfirst : b = false → ∀ p ∈ xs, exponent X A + 2*exponent X p ≤ L) :
    let T := xs.map (exponent X)
    (∀ k : ℕ, k < T.length → 2*(T[k]?.getD 0)+(T.take k).sum ≤ L-exponent X A) ∧
      ∀ w ∈ T, 0 ≤ w := by
  refine ⟨?_,?_⟩
  · induction xs generalizing A b with
    | nil => simp
    | cons p xs ih =>
      obtain ⟨hpg,hs'⟩ := List.pairwise_cons.mp hs
      have hp := hpos p List.mem_cons_self
      have hpos' : ∀ q ∈ xs, 0 < q := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
      have hb : b = true → exponent X A + 3*exponent X p < L := by
        rintro rfl
        rw [riCond,ite_eq_left rfl] at h
        exact (sieve_guard_exp hX hA hp).mp
          ((guardPass_some _ _ _).mpr (by exact_mod_cast h.1))
      have hr : riCond (!b) ⌈(X:ℝ)^L⌉₊ (↑(A*p):ℝ) xs := by
        rw [Nat.cast_mul]
        cases b
        · exact h
        · rw [riCond,ite_eq_left rfl] at h
          exact h.2
      have hfirst' : (!b) = false → ∀ q ∈ xs, exponent X (A*p) + 2*exponent X q ≤ L := by
        intro he q hq
        have hb' : b = true := by simpa using he
        rw [sieve_exponent_mul hA hp]
        linarith only [hb hb',sieve_exponent_mono hX (hpos' q hq) (hpg q hq).le]
      intro k hk
      cases k with
      | zero =>
        simp only [List.map_cons,List.getElem?_cons_zero,Option.getD_some,
          List.take_zero,List.sum_nil,add_zero]
        cases b
        · linarith only [hfirst rfl p List.mem_cons_self]
        · linarith only [hb rfl,sieve_exponent_nonneg (p := p) hX]
      | succ k =>
        have hh := ih (Nat.mul_pos hA hp) hpos' hs' hr hfirst' k (by simpa using hk)
        rw [sieve_exponent_mul hA hp] at hh
        simp only [List.map_cons,List.getElem?_cons_succ,List.take_succ_cons,List.sum_cons]
        linarith only [hh]
  · intro w hw
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hw
    exact sieve_exponent_nonneg hX

end ChenTriangle

end PartSieveRosserTail

section PartSieveLayerGrid

open Real ChenSwitch BuchstabSwitching

namespace ChenTriangle

private theorem cut_forall₂ {α β : Type} {r : α → β → Prop}
    {a b : List α} {l : List β} (h : List.Forall₂ r (a++b) l) :
    ∃ c d, l = c++d ∧ List.Forall₂ r a c ∧ List.Forall₂ r b d := by
  induction a generalizing l with
  | nil => exact ⟨[],l,rfl,.nil,h⟩
  | cons x a ih =>
    obtain - | ⟨hx,h⟩ := h
    obtain ⟨c,d,rfl,hc,hd⟩ := ih h
    exact ⟨_::c,d,rfl,.cons hx hc,hd⟩

private theorem grid_lower_sum {c : ℝ} {a b : List ℝ}
    (h : List.Forall₂ (fun u v => c*u ≤ v) a b) : c*a.sum ≤ b.sum := by
  induction h with
  | nil => simp
  | cons he _ ih =>
    rw [List.sum_cons,List.sum_cons,mul_add]
    exact add_le_add he ih

/-- Move a placement from the left endpoints of the mesh to the actual
factors. The total increase E is charged only once, with maximal
coefficient five, even when several factors have the same endpoint. -/
theorem SieveColumns.grid_transfer {δ t t' ρ E η : ℝ} {a b c U V : List ℝ}
    (h : SieveColumns 0 t a.sum b.sum c.sum)
    (hp : U.Perm (a++b++c)) (hgrid : List.Forall₂ (fun x y => (1-ρ)*x ≤ y) U V)
    (hE : V.sum ≤ (1-ρ)*U.sum+E)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (ht : 2/7 ≤ t) (ht' : t ≤ 3/7)
    (hne : |t'-t| ≤ η) (hmargin : δ + 5*E + 2*η ≤ ρ/7) :
    ∃ A B C : List ℝ, V.Perm (A++B++C) ∧ SieveColumns δ t' A.sum B.sum C.sum := by
  obtain ⟨l,hrel,hperm⟩ := List.perm_comp_forall₂ hp.symm hgrid
  obtain ⟨d,C,rfl,hd,hC⟩ := cut_forall₂ hrel
  obtain ⟨A,B,rfl,hA,hB⟩ := cut_forall₂ hd
  have h₁ := grid_lower_sum hA
  have h₂ := grid_lower_sum hB
  have h₃ := grid_lower_sum hC
  rw [← hperm.sum_eq,hp.sum_eq] at hE
  simp only [List.sum_append,mul_add] at hE
  have hs := h.contract ht ht' hρ hρ'
  obtain ⟨hl,hr⟩ := abs_le.mp hne
  refine ⟨A,B,C,hperm.symm,?_,?_,?_⟩
  · linarith only [hmargin,h₁,h₂,h₃,hE,hs.1,hl,hr]
  · linarith only [hmargin,h₁,h₂,h₃,hE,hs.2.1,hl,hr]
  · linarith only [hmargin,h₁,h₂,h₃,hE,hs.2.2,hl,hr]

private theorem grid_tail_bounds {d : ℝ} (hd : 0 < d) (xs : List ℝ) :
    (∀ c : ℝ, (∀ k : ℕ, k < xs.length → 2*xs[k]?.getD 0 + (xs.take k).sum ≤ d*c) →
      let ys := xs.map (· / d)
      ∀ k : ℕ, k < ys.length → 2*ys[k]?.getD 0 + (ys.take k).sum ≤ c) ∧
    List.Forall₂ (fun a b => d*a ≤ b) (xs.map (· / d)) xs ∧
    d*(xs.map (· / d)).sum = xs.sum := by
  induction xs with
  | nil => exact ⟨by simp,.nil,by simp⟩
  | cons x xs ih =>
    refine ⟨?_,.cons (mul_div_cancel₀ x hd.ne').le ih.2.1,?_⟩
    · intro c ht ys k hk
      dsimp only [ys] at hk ⊢
      cases k with
      | zero =>
        have h := ht 0 (by simp)
        simp only [List.map_cons,List.getElem?_cons_zero,Option.getD_some,List.take_zero,
          List.sum_nil,add_zero] at h ⊢
        rw [← mul_div_assoc,div_le_iff₀ hd,mul_comm c]
        exact h
      | succ k =>
        have hs : ∀ i : ℕ, i < xs.length → 2*xs[i]?.getD 0 + (xs.take i).sum ≤ d*(c-x/d) := by
          intro i hi
          have hh := ht (i+1) (by simpa using hi)
          simp only [List.getElem?_cons_succ,List.take_succ_cons,List.sum_cons] at hh
          rw [mul_sub,mul_div_cancel₀ _ hd.ne']
          linarith only [hh]
        have hh := ih.1 _ hs k (by simpa using hk)
        simp only [List.map_cons,List.getElem?_cons_succ,List.take_succ_cons,List.sum_cons]
        linarith only [hh]
    · rw [List.map_cons,List.sum_cons,mul_add,mul_div_cancel₀ _ hd.ne',ih.2.2,List.sum_cons]

/-- Place a normalized initial product plus an actual Rosser tail, then use the
uniform contraction to pay for the mesh and source-angle errors. -/
theorem LayerSeed.grid_place {δ t t' ρ E η L : ℝ} {F G T : List ℝ}
    (h : LayerSeed L t F) (hgrid : List.Forall₂ (fun x y => (1-ρ)*x ≤ y) F G)
    (hE : G.sum ≤ (1-ρ)*F.sum+E) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (ht : 2/7 ≤ t) (ht' : t ≤ 3/7)
    (hne : |t'-t| ≤ η) (hmargin : δ + 5*E + 2*η ≤ ρ/7)
    (hT : ∀ k : ℕ, k < T.length → 2*T[k]?.getD 0 + (T.take k).sum ≤ (1-ρ)*L-G.sum)
    (h0 : ∀ v ∈ T, 0 ≤ v) :
    ∃ A B C : List ℝ, (G++T).Perm (A++B++C) ∧ SieveColumns δ t' A.sum B.sum C.sum := by
  have hd : 0 < 1-ρ := sub_pos.mpr hρ'
  obtain ⟨hb,hfor,hsum⟩ := grid_tail_bounds hd T
  have hh := hb (L-F.sum) (fun k hk => (hT k hk).trans (by
    rw [mul_sub]
    exact sub_le_sub_left (grid_lower_sum hgrid) _))
  obtain ⟨A,B,C,hperm,hshape⟩ := h.place (T.map (· / (1-ρ))) hh (by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact div_nonneg (h0 x hx) hd.le)
  apply hshape.grid_transfer hperm (List.rel_append hgrid hfor) _ hρ hρ'.le ht ht' hne hmargin
  rw [List.sum_append,List.sum_append,mul_add,hsum]
  linarith only [hE]

end ChenTriangle

end PartSieveLayerGrid

section PartSieveLayerPolicy

open Real ChenSwitch Finset
open scoped Classical

namespace ChenTriangle

noncomputable section

/-- Local levels are chosen on the normalized mesh. All three source
angles can enter the construction of these two functions. -/
structure LayerPolicy where
  third : ℝ → ℝ → ℝ → ℝ
  fourth : ℝ → ℝ → ℝ → ℝ → ℝ

namespace LayerPolicy

structure Valid (C : LayerPolicy) (a b c : ℝ) : Prop where
  lower : ∀ x y z, 4/7 ≤ C.third x y z
  higher : ∀ x y z w, C.third x y z ≤ C.fourth x y z w
  upper : ∀ x y z w, C.fourth x y z w ≤ 5/8
  triple : ∀ x y z, LayerDomain (C.third x y z) x y z →
    LayerTest (C.third x y z) x y z a b c
  four : ∀ x y z w, LayerDomain (C.third x y z) x y z → w ≤ z →
    C.fourth x y z w = C.third x y z ∨ FourthTest (C.fourth x y z w) x y z w a b c

theorem Valid.third_le {C : LayerPolicy} {a b c : ℝ} (h : C.Valid a b c) (x y z : ℝ) :
    C.third x y z ≤ 5/8 := (h.higher x y z 0).trans (h.upper x y z 0)

def key (N X : ℕ) (ρ : ℝ) (p : ℕ) : Fin (N+1) :=
  ⟨min ⌊exponent X p/(1-ρ)*N⌋₊ N,Nat.lt_succ_of_le (min_le_right _ _)⟩

def tick {N : ℕ} (i : Fin (N+1)) : ℝ := i.val / (N:ℝ)

def rep (N X : ℕ) (ρ : ℝ) (p : ℕ) : ℝ := tick (key N X ρ p)

def level (X : ℕ) (ρ L : ℝ) : ℕ := ⌈(X:ℝ)^((1-ρ)*L)⌉₊

theorem level_bounds {X : ℕ} {ρ L : ℝ} (hX : 1 < (X:ℝ))
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hl : 4/7 ≤ L) (hu : L ≤ 5/8) :
    2 ≤ level X ρ L ∧ level X ρ L ≤ X := by
  constructor
  · have hl' : 0 < L := by linarith
    exact Nat.lt_ceil.mpr (by simpa using Real.one_lt_rpow hX (mul_pos (sub_pos.mpr hρ') hl'))
  · exact Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le hX.le
      (show (1-ρ)*L ≤ 1 by nlinarith)).trans_eq (Real.rpow_one _))

theorem rep_mono {X N p q : ℕ} {ρ : ℝ}
    (hX : 1 < (X:ℝ)) (hρ : ρ < 1) (hp : 0 < p) (hpq : p ≤ q) :
    rep N X ρ p ≤ rep N X ρ q := by
  unfold rep tick key
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  exact min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (sieve_exponent_mono hX hp hpq) (sub_pos.mpr hρ).le)
    (Nat.cast_nonneg _))) le_rfl

theorem rep_nonneg (X N p : ℕ) (ρ : ℝ) : 0 ≤ rep N X ρ p :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem rep_bounds {X N p : ℕ} {ρ : ℝ}
    (hX : 1 < (X:ℝ)) (hN : 0 < N) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hp : exponent X p ≤ 1-ρ) :
    (1-ρ)*rep N X ρ p ≤ exponent X p ∧
    exponent X p ≤ (1-ρ)*rep N X ρ p + 1/N := by
  have h₁ : 0 < 1-ρ := sub_pos.mpr hρ'
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let t := exponent X p/(1-ρ)*(N:ℝ)
  have ht : 0 ≤ t := mul_nonneg (div_nonneg (sieve_exponent_nonneg hX) h₁.le) hn.le
  have ht' : t ≤ N := mul_le_of_le_one_left hn.le ((div_le_one h₁).mpr hp)
  have hf : ⌊t⌋₊ ≤ N := Nat.cast_le.mp ((Nat.floor_le ht).trans ht')
  have he : rep N X ρ p = (⌊t⌋₊:ℝ)/N := by
    change ((min ⌊t⌋₊ N:ℕ):ℝ)/N = _
    rw [min_eq_left hf]
  rw [he]
  have hEq : (1-ρ)*t = exponent X p * N := by
    dsimp [t]
    rw [← mul_assoc,mul_div_cancel₀ _ h₁.ne']
  rw [← mul_div_assoc,div_le_iff₀ hn,← add_div,le_div_iff₀ hn,← hEq]
  constructor
  · exact mul_le_mul_of_nonneg_left (Nat.floor_le ht) h₁.le
  · have h := (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one t).le h₁.le)
    rw [mul_add,mul_one] at h
    linarith only [h,hρ]

def afterThree (C : LayerPolicy) (N X : ℕ) (ρ : ℝ) (cut : ℕ)
    (x y z : ℝ) : SieveRecipe :=
  .step cut (level X ρ (C.third x y z)) (N+1) (key N X ρ) (fun _ => none)
    (fun j => .leaf (level X ρ (C.fourth x y z (tick j))))

def afterTwo (C : LayerPolicy) (N X : ℕ) (ρ : ℝ) (cut : ℕ) (x y : ℝ) : SieveRecipe :=
  .step cut (level X ρ (4/7)) (N+1) (key N X ρ)
    (fun i => some (level X ρ (C.third x y (tick i))))
    (fun i => C.afterThree N X ρ cut x y (tick i))

def afterOne (C : LayerPolicy) (N X : ℕ) (ρ : ℝ) (cut : ℕ) (x : ℝ) : SieveRecipe :=
  .step 0 (level X ρ (4/7)) (N+1) (key N X ρ) (fun _ => none)
    (fun i => C.afterTwo N X ρ cut x (tick i))

/-- All members of a band have one common level. The initial cubic
test and the third cubic test use the exact products of primes. -/
def recipe (C : LayerPolicy) (N X : ℕ) (ρ : ℝ) (cut : ℕ) : SieveRecipe :=
  .step 0 (level X ρ (4/7)) (N+1) (key N X ρ) (fun _ => some (level X ρ (5/8)))
    (fun i => C.afterOne N X ρ cut (tick i))

theorem recipe_slots (C : LayerPolicy) (N X : ℕ) (ρ : ℝ) (cut : ℕ) :
    (C.recipe N X ρ cut).slots = 1+(N+1)*(1+(N+1)*(1+(N+1)*(1+(N+1)))) := by
  simp [recipe,afterOne,afterTwo,afterThree,SieveRecipe.slots]

theorem Valid.levels {C : LayerPolicy} {a b c ρ : ℝ} {N X cut : ℕ}
    (h : C.Valid a b c) (hX : 1 < (X:ℝ)) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    (C.recipe N X ρ cut).Levels X := by
  have h₀ := level_bounds hX hρ hρ' (L:=4/7) le_rfl (by norm_num)
  have h₁ := level_bounds hX hρ hρ' (L:=5/8) (by norm_num) le_rfl
  have h₃ (x y z : ℝ) := level_bounds hX hρ hρ' (h.lower x y z) (h.third_le x y z)
  have h₄ (x y z w : ℝ) := level_bounds hX hρ hρ'
    ((h.lower x y z).trans (h.higher x y z w)) (h.upper x y z w)
  simp [recipe,afterOne,afterTwo,afterThree,SieveRecipe.Levels,h₀,h₁,h₃,h₄]

end LayerPolicy

end

end ChenTriangle

end PartSieveLayerPolicy

section PartSieveLayerRectPolicy

open Set

namespace ChenTriangle.LayerPolicy

private theorem layer_angles_iff (f : ℝ → Prop) (a b c : ℝ) :
    (∃ t, (t=a ∨ t=b ∨ t=c) ∧ f t) ↔ f a ∨ f b ∨ f c := by
  constructor
  · rintro ⟨t,rfl|rfl|rfl,ht⟩
    · exact Or.inl ht
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr ht)
  · rintro (ha|hb|hc)
    · exact ⟨a,Or.inl rfl,ha⟩
    · exact ⟨b,Or.inr (Or.inl rfl),hb⟩
    · exact ⟨c,Or.inr (Or.inr rfl),hc⟩

private theorem layer_r_closed (r : ℝ) : IsClosed {L : ℝ | LayerR L r} := by
  simp only [LayerR,ofPred_and]
  exact (isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le continuous_const (by fun_prop))

private theorem layer_x_closed (x y z : ℝ) : IsClosed {L : ℝ | LayerX L x y z} := by
  simp only [LayerX,ofPred_or]
  exact (layer_r_closed _).union ((layer_r_closed _).union ((layer_r_closed _).union
    ((layer_r_closed _).union (layer_r_closed _))))

private theorem layer_q_closed (q t : ℝ) : IsClosed {L : ℝ | LayerQ L q t} := by
  simp only [LayerQ,ofPred_and]
  exact isClosed_const.inter
    (isClosed_le continuous_const (by fun_prop))

private theorem layer_t_closed (p z t : ℝ) : IsClosed {L : ℝ | LayerT L p z t} := by
  simp only [LayerT,ofPred_or,ofPred_and]
  exact ((isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le continuous_const (by fun_prop))).union
    (((isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const (by fun_prop))).union
      (((isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le continuous_const (by fun_prop))).union
        ((layer_q_closed _ _).union (layer_q_closed _ _))))

private theorem layer_rect_closed (x y z a b c : ℝ) :
    IsClosed {L : ℝ | LayerRect L x y z a b c} := by
  simp only [LayerRect,layer_angles_iff,ofPred_or]
  exact (layer_x_closed _ _ _).union
    ((layer_t_closed _ _ _).union ((layer_t_closed _ _ _).union (layer_t_closed _ _ _)))

private theorem fourth_r_closed (P r : ℝ) : IsClosed {L : ℝ | FourthR L P r} := by
  simp only [FourthR,ofPred_and]
  exact (isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le continuous_const (by fun_prop))

private theorem fourth_x_closed (x y z w : ℝ) : IsClosed {L : ℝ | FourthX L x y z w} := by
  simp only [FourthX,ofPred_or]
  exact (fourth_r_closed _ _).union ((fourth_r_closed _ _).union
    ((fourth_r_closed _ _).union ((fourth_r_closed _ _).union
      ((fourth_r_closed _ _).union ((fourth_r_closed _ _).union (fourth_r_closed _ _))))))

private theorem fourth_t_closed (p z w t : ℝ) : IsClosed {L : ℝ | FourthT L p z w t} := by
  simp only [FourthT,ofPred_or,ofPred_and]
  exact ((isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le continuous_const (by fun_prop))).union
    (((isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const (by fun_prop))).union
      ((layer_q_closed _ _).union (layer_q_closed _ _)))

private theorem fourth_test_closed (x y z w a b c : ℝ) :
    IsClosed {L : ℝ | FourthTest L x y z w a b c} := by
  simp only [FourthTest,layer_angles_iff,ofPred_or]
  exact (fourth_x_closed _ _ _ _).union ((fourth_t_closed _ _ _ _).union
    ((fourth_t_closed _ _ _ _).union (fourth_t_closed _ _ _ _)))

private noncomputable def rectLevels (A : ℝ) (f : ℝ → Prop) : Set ℝ :=
  Icc A (5/8) ∩ ({A} ∪ {L | f L})

private theorem rectLevels_base {A : ℝ} (hA : A ≤ 5/8) (f : ℝ → Prop) :
    A ∈ rectLevels A f :=
  ⟨⟨le_rfl,hA⟩,Or.inl rfl⟩

private theorem rectLevels_bdd (A : ℝ) (f : ℝ → Prop) :
    BddAbove (rectLevels A f) := ⟨5/8,fun _ h => h.1.2⟩

private theorem rectLevels_sup_mem {A : ℝ} (hA : A ≤ 5/8) {f : ℝ → Prop}
    (hf : IsClosed {L | f L}) : sSup (rectLevels A f) ∈ rectLevels A f :=
  (isClosed_Icc.inter (isClosed_singleton.union hf)).csSup_mem
    ⟨A,rectLevels_base hA f⟩ (rectLevels_bdd A f)

noncomputable def rectThird (x y z a b c : ℝ) : ℝ :=
  sSup (rectLevels (4/7) (fun L => LayerRect L x y z a b c))

noncomputable def rectFourth (x y z w a b c : ℝ) : ℝ :=
  let A := rectThird x y z a b c
  sSup (rectLevels A (fun L => FourthTest L x y z w a b c))

noncomputable def rectPolicy (a b c : ℝ) : LayerPolicy where
  third x y z := rectThird x y z a b c
  fourth x y z w := rectFourth x y z w a b c

theorem rectThird_spec (x y z a b c : ℝ) :
    rectThird x y z a b c ∈ Icc (4/7) (5/8) ∧
      (rectThird x y z a b c = 4/7 ∨ LayerRect (rectThird x y z a b c) x y z a b c) :=
  rectLevels_sup_mem (by norm_num) (layer_rect_closed x y z a b c)

theorem rectFourth_spec (x y z w a b c : ℝ) :
    rectFourth x y z w a b c ∈ Icc (rectThird x y z a b c) (5/8) ∧
      (rectFourth x y z w a b c = rectThird x y z a b c ∨
        FourthTest (rectFourth x y z w a b c) x y z w a b c) :=
  rectLevels_sup_mem (rectThird_spec x y z a b c).1.2 (fourth_test_closed x y z w a b c)

theorem rectPolicy_valid {a b c : ℝ}
    (ha : 2/7 ≤ a) (hb : 2/7 ≤ b) (hc : 2/7 ≤ c) (hs : a+b+c=1) :
    (rectPolicy a b c).Valid a b c := by
  constructor
  · intro x y z
    exact (rectThird_spec x y z a b c).1.1
  · intro x y z w
    exact (rectFourth_spec x y z w a b c).1.1
  · intro x y z w
    exact (rectFourth_spec x y z w a b c).1.2
  · intro x y z h
    rcases (rectThird_spec x y z a b c).2 with he|hr
    · change LayerTest (rectThird x y z a b c) x y z a b c
      rw [he]
      exact (LayerRect.base h.first h.order₁ ha hb hc hs).toTest
    · exact hr.toTest
  · intro x y z w _ _
    exact (rectFourth_spec x y z w a b c).2

theorem rectThird_level_iff {L x y z a b c : ℝ} (hL : 4/7 < L) (hD : L ≤ 5/8) :
    L ≤ rectThird x y z a b c ↔ LayerRect L x y z a b c := by
  constructor
  · intro h
    rcases (rectThird_spec x y z a b c).2 with he|hr
    · exact False.elim (hL.not_ge (h.trans_eq he))
    · exact hr.lower h
  · intro h
    exact le_csSup (rectLevels_bdd (4/7) _) ⟨⟨hL.le,hD⟩,Or.inr h⟩

theorem rectFourth_level_iff {L x y z w a b c : ℝ} (hL : rectThird x y z a b c < L)
    (hD : L ≤ 5/8) :
    L ≤ rectFourth x y z w a b c ↔ FourthTest L x y z w a b c := by
  constructor
  · intro h
    rcases (rectFourth_spec x y z w a b c).2 with he|hr
    · exact False.elim (hL.not_ge (h.trans_eq he))
    · exact hr.lower h
  · intro h
    exact le_csSup (rectLevels_bdd (rectThird x y z a b c) _) ⟨⟨hL.le,hD⟩,Or.inr h⟩

end ChenTriangle.LayerPolicy

end PartSieveLayerRectPolicy
