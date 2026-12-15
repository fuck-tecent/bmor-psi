import Conjectures.Goldbach.Anon16Fermat7p11.Part14Minors
import Conjectures.Goldbach.Anon16Fermat7p11.Part14Gauss

noncomputable section
namespace F711.HeightData.Geo
open Valuative

abbrev F := Valuative.U K
abbrev L := AlgebraicClosure F
abbrev liftF := algebraMap F L
abbrev Place := {W : ValuationSubring L // ∀ a, liftF (ground K a) ∈ W}

theorem charF : CharZero F := by
  constructor
  intro n m h
  apply Nat.cast_injective (R := K)
  apply (ground K).injective
  simpa only [map_natCast] using h

theorem descend (x : L) (h : ∀ σ : L ≃ₐ[F] L, σ x = x) : ∃ y : F, liftF y = x := by
  let := charF
  exact (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) x).mpr h

/-- A local extension of a valuation ring reflects all comparisons. -/
theorem extend (V : ValuationSubring F) (hV : ∀ a, ground K a ∈ V) :
    ∃ W : Place, ∀ x y : F, W.val.valuation (liftF x) ≤ W.val.valuation (liftF y) →
      V.valuation x ≤ V.valuation y := by
  let f : V →+* L := liftF.comp V.toSubring.subtype
  obtain ⟨W,hW,hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  let g : V →+* W := f.codRestrict W.toSubring hW
  have reflect (x : F) (hx : liftF x ∈ W) : x ∈ V := by
    by_contra h
    have hx0 : x ≠ 0 := fun e => h (e.symm ▸ V.zero_mem)
    let a : V := ⟨x⁻¹,(V.mem_or_inv_mem x).resolve_left h⟩
    let b : W := ⟨liftF x,hx⟩
    have hab : g a * b = 1 := by
      apply Subtype.ext
      change liftF x⁻¹ * liftF x = 1
      rw [← map_mul,inv_mul_cancel₀ hx0,map_one]
    have hu : IsUnit a := IsUnit.of_map g a (IsUnit.of_mul_eq_one _ hab)
    have hv := (V.valuation_eq_one_iff a).mp hu
    change V.valuation x⁻¹ = 1 at hv
    rw [map_inv₀,inv_eq_one] at hv
    exact h ((V.valuation_le_one_iff x).mp hv.le)
  refine ⟨⟨W,fun a => hW ⟨_,hV a⟩⟩,?_⟩
  intro x y h
  obtain ⟨r,hr⟩ := (W.valuation_le_iff _ _).mp h
  by_cases hy : y = 0
  · rw [hy,map_zero,mul_zero] at hr
    have hx : x = 0 := liftF.injective (hr.symm.trans (map_zero _).symm)
    rw [hx,hy]
  have he : liftF (x/y) = r := by
    rw [map_div₀,div_eq_iff ((map_ne_zero_iff liftF liftF.injective).mpr hy)]
    exact hr.symm
  exact (V.valuation_le_iff _ _).mpr ⟨⟨_,reflect (x/y) (he.symm ▸ r.prop)⟩,div_mul_cancel₀ x hy⟩

end F711.HeightData.Geo
end

noncomputable section
namespace F711.HeightData.Geo
open Valuative

abbrev Logs := Additive ((W : Place) → W.val.ValueGroupˣ)

def principal : Additive Fˣ →+ Logs where
  toFun x := Additive.ofMul fun W =>
    Units.map W.val.valuation.toMonoidHom (Units.map liftF.toMonoidHom x.toMul)
  map_zero' := by
    change (fun W : Place => Units.map W.val.valuation.toMonoidHom
      (Units.map liftF.toMonoidHom 1)) = (1 : (W : Place) → W.val.ValueGroupˣ)
    ext W
    simp
  map_add' x y := by
    apply Additive.toMul.injective
    funext W
    change Units.map W.val.valuation.toMonoidHom
      (Units.map liftF.toMonoidHom (x.toMul * y.toMul)) = _ * _
    rw [map_mul,map_mul]
    rfl

abbrev Classes := Logs ⧸ principal.range
abbrev project := QuotientAddGroup.mk' principal.range

variable {ι κ : Type}

def level (W : Place) (x : L) : W.val.ValueGroupˣ := by
  classical
  exact if h : x = 0 then 1 else Units.mk0 _ (W.val.valuation.ne_zero_iff.mpr h)

theorem level_val (W : Place) {x : L} (hx : x ≠ 0) :
    (level W x).val = W.val.valuation x := by
  simp [level,hx]

def value (x : L) : Logs := Additive.ofMul fun W => level W x

theorem value_principal (x : F) : project (value (liftF x)) = 0 := by
  rw [project,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  by_cases h : x = 0
  · rw [h,map_zero]
    have hz : value 0 = 0 := by
      apply Additive.toMul.injective
      funext W
      change level W 0 = 1
      simp [level]
    rw [hz]
    exact AddSubgroup.zero_mem _
  refine ⟨Additive.ofMul (Units.mk0 x h),?_⟩
  apply Additive.toMul.injective
  funext W
  apply Units.ext
  exact (level_val W ((map_ne_zero_iff liftF liftF.injective).mpr h)).symm

variable [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]

def pick (W : Place) (x : ι → L) : ι := (Finite.exists_max (W.val.valuation ∘ x)).choose

theorem pick_le (W : Place) (x : ι → L) (i : ι) :
    W.val.valuation (x i) ≤ W.val.valuation (x (pick W x)) :=
  (Finite.exists_max (W.val.valuation ∘ x)).choose_spec i

def peak (x : ι → L) : Logs := Additive.ofMul fun W => level W (x (pick W x))

theorem peak_val (W : Place) {x : ι → L} (h : x ≠ 0) :
    ((peak x).toMul W).val = W.val.valuation (x (pick W x)) := by
  apply level_val
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact W.val.valuation.pos_iff.mp ((W.val.valuation.pos_iff.mpr hi).trans_le (pick_le W x i))

theorem peak_eq {x : ι → L} (hx : x ≠ 0) (z : Logs)
    (h : ∀ W : Place, (∀ i, W.val.valuation (x i) ≤ (z.toMul W).val) ∧
       ∃ i, W.val.valuation (x i) = (z.toMul W).val) : peak x = z := by
  apply Additive.toMul.injective
  funext W
  apply Units.ext
  rw [peak_val W hx]
  obtain ⟨hb,i,hi⟩ := h W
  exact le_antisymm (hb _) (hi ▸ pick_le W x i)

theorem compare {x : ι → F} {y : κ → F} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : project (peak (liftF ∘ x)) = project (peak (liftF ∘ y))) :
    ∃ c : F, c ≠ 0 ∧ ∀ V : ValuationSubring F, (∀ a, ground K a ∈ V) →
      ∀ i, ∃ k, V.valuation (x i) ≤ V.valuation (c * y k) := by
  have h : peak (liftF ∘ x) - peak (liftF ∘ y) ∈ principal.range := by
    rw [← QuotientAddGroup.eq_zero_iff,← QuotientAddGroup.mk'_apply,map_sub]
    exact sub_eq_zero.mpr he
  obtain ⟨c,hc⟩ := h
  refine ⟨c.toMul.val,c.toMul.ne_zero,fun V hV i => ?_⟩
  obtain ⟨W,hw⟩ := extend V hV
  let j := pick W (liftF ∘ y)
  refine ⟨j,hw _ _ ?_⟩
  have hn {α : Type} {z : α → F} (hz : z ≠ 0) : liftF ∘ z ≠ 0 := by
    intro eq
    apply hz
    ext i
    exact liftF.injective ((congrFun eq i).trans (map_zero _).symm)
  have e := congrArg (fun l : Logs => (l.toMul W).val) (eq_sub_iff_add_eq.mp hc)
  change ((principal c).toMul W).val * ((peak (liftF ∘ y)).toMul W).val =
    ((peak (liftF ∘ x)).toMul W).val at e
  rw [peak_val W (hn hx),peak_val W (hn hy)] at e
  rw [map_mul,map_mul]
  exact (pick_le W (liftF ∘ x) i).trans_eq e.symm

end F711.HeightData.Geo
end

noncomputable section
namespace F711.HeightData.Geo
open Valuative Filter Polynomial

variable {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]

def points (x : ℕ → ι → K) : ι → L := liftF ∘ Valuative.seq x
def cost (x : ℕ → ι → K) : Classes := project (peak (points x))

omit [Nonempty ι] in
theorem seq_ne {x : ℕ → ι → K} (h : ∀ n, x n ≠ 0) :
    Valuative.seq x ≠ 0 := by
  intro e
  have he : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ i, x n i = 0 :=
    eventually_all.mpr fun i => Germ.coe_eq.mp (congrFun e i)
  obtain ⟨n,hn⟩ := he.exists
  exact h n (funext hn)

omit [Nonempty ι] in
theorem points_ne {x : ℕ → ι → K} (h : ∀ n, x n ≠ 0) : points x ≠ 0 := by
  intro e
  exact seq_ne h (funext fun i => liftF.injective ((congrFun e i).trans (map_zero _).symm))

theorem cost_join {x : ℕ → ι → K} {y : ℕ → κ → K}
    (hx : ∀ n, x n ≠ 0) (hy : ∀ n, y n ≠ 0) :
    cost (fun n => Frame.join (x n) (y n)) = cost x + cost y := by
  unfold cost
  rw [← map_add]
  apply congrArg project
  refine peak_eq (points_ne fun n => Frame.join_ne (hx n) (hy n)) _ ?_
  intro W
  have e (i : ι) (j : κ) :
      points (fun n => Frame.join (x n) (y n)) (i,j) = points x i * points y j :=
    map_mul liftF (Valuative.seq x i) (Valuative.seq y j)
  have h : ((peak (points x) + peak (points y)).toMul W).val =
      ((peak (points x)).toMul W).val * ((peak (points y)).toMul W).val := rfl
  rw [h,peak_val W (points_ne hx),peak_val W (points_ne hy)]
  constructor
  · rintro ⟨i,j⟩
    rw [e,map_mul]
    exact mul_le_mul' (pick_le W _ i) (pick_le W _ j)
  exact ⟨(pick W (points x),pick W (points y)),by rw [e,map_mul]⟩

theorem cost_pow {x : ℕ → ι → K} (hx : ∀ n, x n ≠ 0) (k : ℕ) :
    cost (fun n => x n ^ k) = k • cost x := by
  unfold cost
  rw [← map_nsmul]
  apply congrArg project
  refine peak_eq (points_ne fun n => Frame.power_ne (hx n) k) _ ?_
  intro W
  have e (i : ι) : points (fun n => x n ^ k) i = points x i ^ k := by
    unfold points
    simp only [Function.comp_apply,← map_pow]
    congr 1
  have h : ((k • peak (points x)).toMul W).val = ((peak (points x)).toMul W).val ^ k := by
    change (((peak (points x)).toMul ^ k) W).val = _
    rw [Pi.pow_apply,Units.val_pow_eq_pow_val]
  rw [h,peak_val W (points_ne hx)]
  exact ⟨fun i => by rw [e,map_pow]; exact pow_le_pow_left₀ zero_le (pick_le W _ i) k,
    ⟨pick W (points x),by rw [e,map_pow]⟩⟩

variable {p : K[X]}

abbrev Rows := Fin 5 → Fin 11 ⊕ Fin 5
def detRows (a : Pair p) (s : Rows) := a.minors (.inr s)

theorem cost_minors (a : ℕ → Pair p) :
    cost (Pair.minors ∘ a) = cost (detRows ∘ a) := by
  apply congrArg project
  apply peak_eq (points_ne fun n => (a n).minors_ne)
  intro W
  let x := points (Pair.minors ∘ a)
  let y := points (detRows ∘ a)
  have H (i : Pair.Idx) : W.val.valuation (x i) ≤ W.val.valuation (y (pick W y)) := by
    obtain ⟨s,hs⟩ := Pair.minors_dominated_map a liftF W.val i
    exact hs.trans (pick_le W y s)
  have hne : y (pick W y) ≠ 0 := by
    apply W.val.valuation.pos_iff.mp
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (points_ne (x := Pair.minors ∘ a) fun n => (a n).minors_ne)
    exact (W.val.valuation.pos_iff.mpr hi).trans_le (H i)
  change (∀ i, W.val.valuation (x i) ≤ (level W (y (pick W y))).val) ∧
    ∃ i, W.val.valuation (x i) = (level W (y (pick W y))).val
  rw [level_val W hne]
  exact ⟨H,.inr (pick W y),rfl⟩

def weight (a : ℕ → Pair p) : Classes :=
  2 • cost (detRows ∘ a) - cost (Pair.powers ∘ a)

theorem defect (w : ℕ → Frame p) :
    cost (Frame.lhs ∘ w) - cost (Frame.rhs ∘ w) =
    2 • weight (Frame.a ∘ w) + 2 • weight (Frame.b ∘ w) -
      weight (Frame.c ∘ w) - weight (Frame.d ∘ w) := by
  let a := Frame.a ∘ w
  let b := Frame.b ∘ w
  let c := Frame.c ∘ w
  let d := Frame.d ∘ w
  have m (a : ℕ → Pair p) (n) : (Pair.minors ∘ a) n ≠ 0 := (a n).minors_ne
  have u (a : ℕ → Pair p) (n) : (Pair.powers ∘ a) n ≠ 0 := (a n).powers_ne
  change cost (fun n => Frame.join
    (Frame.join ((Pair.minors ∘ a) n ^ 4) ((Pair.minors ∘ b) n ^ 4))
    (Frame.join ((Pair.powers ∘ c) n) ((Pair.powers ∘ d) n))) -
    cost (fun n => Frame.join
    (Frame.join ((Pair.minors ∘ c) n ^ 2) ((Pair.minors ∘ d) n ^ 2))
    (Frame.join ((Pair.powers ∘ a) n ^ 2) ((Pair.powers ∘ b) n ^ 2))) =
    2 • weight a + 2 • weight b - weight c - weight d
  rw [cost_join (fun n => Frame.join_ne (Frame.power_ne (m a n) 4) (Frame.power_ne (m b n) 4))
       (fun n => Frame.join_ne (u c n) (u d n)),
    cost_join (fun n => Frame.join_ne (Frame.power_ne (m c n) 2) (Frame.power_ne (m d n) 2))
       (fun n => Frame.join_ne (Frame.power_ne (u a n) 2) (Frame.power_ne (u b n) 2)),
    cost_join (fun n => Frame.power_ne (m a n) 4) (fun n => Frame.power_ne (m b n) 4),
    cost_join (u c) (u d),
    cost_join (fun n => Frame.power_ne (m c n) 2) (fun n => Frame.power_ne (m d n) 2),
    cost_join (fun n => Frame.power_ne (u a n) 2) (fun n => Frame.power_ne (u b n) 2),
    cost_pow (m a),cost_pow (m b),cost_pow (m c),cost_pow (m d),cost_pow (u a),cost_pow (u b),
    cost_minors,cost_minors,cost_minors,cost_minors]
  unfold weight
  abel

end F711.HeightData.Geo
end

noncomputable section
namespace F711.HeightData.Geo
open Valuative Filter Polynomial
open scoped Classical

variable {p : K[X]}

def poly (u : ℕ → K[X]) : L[X] :=
  ofFn 6 (points (fun n (i : Fin 6) => (u n).coeff i))

def first (a : ℕ → Pair p) := poly (Pair.u ∘ a)
def second (a : ℕ → Pair p) := poly (Pair.v ∘ a)

theorem poly_coeff (u : ℕ → K[X]) {i : ℕ} (hi : i < 6) :
    (poly u).coeff i = liftF (↑(fun n => (u n).coeff i) : F) :=
  ofFn_coeff_eq_val_of_lt _ hi

theorem first_spec (a : ℕ → Pair p) : (first a).Monic ∧ (first a).natDegree ≤ 5 ∧
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (a n).u.natDegree = (first a).natDegree := by
  have hd : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ d : Fin 6, (a n).u.natDegree = d.val :=
    Eventually.of_forall fun n => ⟨⟨_,Nat.lt_succ_of_le (a n).small⟩,rfl⟩
  obtain ⟨d,hd'⟩ := Ultrafilter.eventually_exists_iff.mp hd
  have hl : (first a).coeff d = 1 := by
    rw [first,poly_coeff _ d.isLt,← map_one liftF]
    apply congrArg liftF
    apply Germ.coe_eq.mpr
    filter_upwards [hd'] with n hn
    change (a n).u.coeff d = 1
    rw [← hn,(a n).monic.coeff_natDegree]
  have hu : (first a).natDegree ≤ d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    by_cases h : i < 6
    · rw [first,poly_coeff _ h,← map_zero liftF]
      apply congrArg liftF
      apply Germ.coe_eq.mpr
      filter_upwards [hd'] with n hn
      exact coeff_eq_zero_of_natDegree_lt (hn.trans_lt hi)
    exact ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h)
  have he := le_antisymm hu (le_natDegree_of_ne_zero (by rw [hl]; exact one_ne_zero))
  refine ⟨?_,hu.trans (Nat.le_of_lt_succ d.isLt),he.symm ▸ hd'⟩
  rw [Monic,leadingCoeff,he,hl]

abbrev Pt := L × L
abbrev Divisor := Multiset Pt

def divisor (a : ℕ → Pair p) : Divisor :=
  (first a).roots.map fun x => (x,(second a).eval x)

def xlog (x : L) : Logs := Additive.ofMul fun W =>
  Units.mk0 (max 1 (W.val.valuation x)) (ne_of_gt <| zero_lt_one.trans_le (le_max_left _ _))

def mass (A : Divisor) : Logs := (A.map fun P => xlog P.1).sum

theorem mass_val (W : Place) (s : Multiset L) :
    (((s.map xlog).sum).toMul W).val = (s.map fun x => max 1 (W.val.valuation x)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons]
    exact congrArg (fun t => max 1 (W.val.valuation x) * t) ih

theorem coeff_peak (a : ℕ → Pair p) :
    peak (points (fun n => coeffs (a n).u)) = mass (divisor a) := by
  have hn (n : ℕ) : coeffs (a n).u ≠ 0 := fun e => (one_ne_zero : (1 : K) ≠ 0) (by
    simpa [coeffs] using congrFun e 0)
  apply peak_eq (points_ne hn)
  intro W
  obtain ⟨hm,hd,_⟩ := first_spec a
  have he : points (fun n => coeffs (a n).u) =
      Fin.cons 1 (fun i : Fin 6 => (first a).coeff i) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [points,Function.comp_apply,Valuative.seq,coeffs,Fin.cons_zero]
      exact map_one liftF
    simp only [points,Function.comp_apply,Valuative.seq,coeffs,Fin.cons_succ]
    exact (poly_coeff _ j.isLt).symm
  have em : mass (divisor a) = ((first a).roots.map xlog).sum := by
    rw [mass,divisor,Multiset.map_map]
    rfl
  rw [he,em,mass_val]
  exact Gauss.coeffs7_roots W.val (first a) hm (IsAlgClosed.splits _) hd

theorem powers_cost (a : ℕ → Pair p) :
    cost (Pair.powers ∘ a) = (16 - (first a).natDegree) • project (mass (divisor a)) := by
  have hn (n : ℕ) : coeffs (a n).u ≠ 0 := fun e => (one_ne_zero : (1 : K) ≠ 0) (by
    simpa [coeffs] using congrFun e 0)
  rw [← coeff_peak,← show cost (fun n => coeffs (a n).u) = project (peak (points (fun n => coeffs (a n).u))) from rfl,← cost_pow hn]
  apply congrArg (fun x => project (peak x))
  ext i
  apply congrArg liftF
  apply Germ.coe_eq.mpr
  filter_upwards [(first_spec a).2.2] with n hn'
  simp only [Function.comp_apply,Pair.powers,hn']

abbrev Aut := L ≃ₐ[F] L
def act (σ : Aut) (P : Pt) : Pt := (σ P.1,σ P.2)

theorem poly_fixed (σ : Aut) (u : ℕ → K[X]) : (poly u).map σ.toRingEquiv.toRingHom = poly u := by
  ext i
  rw [coeff_map]
  by_cases hi : i < 6
  · rw [poly_coeff u hi]
    exact σ.commutes _
  rw [poly,ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi),map_zero]

theorem fixed (a : ℕ → Pair p) (σ : Aut) : (divisor a).map (act σ) = divisor a := by
  let f := σ.toRingEquiv.toRingHom
  have h : (first a).roots.map f = (first a).roots := by
    rw [← (IsAlgClosed.splits (first a)).roots_map f]
    exact congrArg Polynomial.roots (poly_fixed σ _)
  rw [divisor,Multiset.map_map]
  conv_rhs => rw [← h,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro x _
  change (f x,f ((second a).eval x)) = (f x,(second a).eval (f x))
  rw [← eval_map_apply,show (second a).map f = second a from poly_fixed σ _]

def Equivariant (f : Pt → L) := ∀ (σ : Aut) (P : Pt), f (act σ P) = σ (f P)

theorem sum_value (s : Multiset L) (hs : ∀ x ∈ s, x ≠ 0) :
    (s.map value).sum = value s.prod := by
  induction s using Multiset.induction_on with
  | empty =>
    apply Additive.toMul.injective
    funext W
    apply Units.ext
    change (1 : W.val.ValueGroup) = (level W 1).val
    rw [level_val W one_ne_zero,map_one]
  | cons x s ih =>
    have hx := hs x (Multiset.mem_cons_self _ _)
    have ht : ∀ y ∈ s, y ≠ 0 := fun y hy => hs y (Multiset.mem_cons_of_mem hy)
    have hn : s.prod ≠ 0 := by
      rw [Ne,Multiset.prod_eq_zero_iff]
      exact fun h => ht 0 h rfl
    rw [Multiset.map_cons,Multiset.sum_cons,ih ht,Multiset.prod_cons]
    apply Additive.toMul.injective
    funext W
    apply Units.ext
    change (level W x).val * (level W s.prod).val = (level W (x * s.prod)).val
    rw [level_val W hx,level_val W hn,level_val W (mul_ne_zero hx hn),map_mul]

theorem vanish (a : ℕ → Pair p) {f : Pt → L} (h : Equivariant f)
    (hn : ∀ P ∈ divisor a, f P ≠ 0) :
    project (((divisor a).map fun P => value (f P)).sum) = 0 := by
  have hg (σ : Aut) : σ ((divisor a).map f).prod = ((divisor a).map f).prod := by
    rw [map_multiset_prod,Multiset.map_map]
    conv_rhs => rw [← fixed a σ,Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl (fun x _ => (h σ x).symm))
  obtain ⟨y,hy⟩ := descend _ hg
  have hs : ∀ x ∈ (divisor a).map f, x ≠ 0 := by
    intro x hx
    obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp hx
    exact hn P hP
  have he := sum_value _ hs
  rw [Multiset.map_map,← hy] at he
  exact (congrArg project he).trans (value_principal y)

end F711.HeightData.Geo
end

noncomputable section
namespace F711.HeightData.Geo
open Valuative Polynomial Descent
open scoped Classical

abbrev Axis := Fin 6 ⊕ Unit

def embedPt (P : Pt) : Axis → L
  | .inl i => P.1 ^ (i : ℕ)
  | .inr _ => P.2

def wedge (P Q : Pt) (i : Axis × Axis) :=
  embedPt P i.1 * embedPt Q i.2 - embedPt Q i.1 * embedPt P i.2

theorem wedge_ne {P Q : Pt} (h : P ≠ Q) : wedge P Q ≠ 0 := by
  intro e
  have ex := congrFun e (.inl 1,.inl 0)
  have ey := congrFun e (.inr (),.inl 0)
  simp [wedge,embedPt,sub_eq_zero] at ex ey
  exact h (Prod.ext ex ey)

theorem peak_flip {P Q : Pt} (h : P ≠ Q) : peak (wedge P Q) = peak (wedge Q P) := by
  refine peak_eq (wedge_ne h) _ (fun W => ?_)
  rw [peak_val W (wedge_ne h.symm)]
  have e (i : Axis × Axis) : W.val.valuation (wedge P Q i) =
      W.val.valuation (wedge Q P i) := W.val.valuation.map_sub_swap _ _
  exact ⟨fun i => (e i).trans_le (pick_le W _ i),_,e _⟩

/-- The embedding with pole bound eleven gives the chordal distance.
The diagonal uses the differential dx/(2y), of order eight at infinity. -/
def localPair (P Q : Pt) : Logs :=
  if P = Q then 5 • xlog P.1
  else peak (wedge P Q) - 5 • (xlog P.1 + xlog Q.1)

theorem localPair_comm (P Q : Pt) : localPair P Q = localPair Q P := by
  by_cases h : P = Q
  · rw [h]
  rw [localPair,localPair,ite_eq_right h,ite_eq_right (Ne.symm h),peak_flip h,add_comm]

def atPoint (A : Divisor) (P : Pt) : Logs := (A.map (fun Q => localPair Q P)).sum

def total (A E : Divisor) : Logs := (E.map (atPoint A)).sum

theorem total_comm (A E : Divisor) : total A E = total E A := by
  unfold total atPoint
  rw [Multiset.sum_map_sum_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro x _
  apply congrArg Multiset.sum
  exact Multiset.map_congr rfl fun y _ => localPair_comm _ _

variable {p : K[X]}

def pairing (a b : ℕ → Pair p) : Classes := project (total (divisor a) (divisor b))

theorem pairing_comm (a b : ℕ → Pair p) : pairing a b = pairing b a :=
  congrArg project (total_comm _ _)

def empty (p : K[X]) : Pair p :=
  ⟨1,0,monic_one,by simp,by simp,⟨0,1,by simp⟩,one_dvd _⟩

theorem empty_divisor (p : K[X]) : divisor (fun _ => empty p) = 0 := by
  have h := (first_spec (fun _ => empty p)).2.2
  obtain ⟨n,hn⟩ := h.exists
  rw [divisor,Multiset.map_eq_zero,← Multiset.card_eq_zero,
      (IsAlgClosed.splits _).natDegree_eq_card_roots.symm,← hn]
  exact natDegree_one

theorem bar_section (a : Pair p) : a.Section a.bar (empty p) (base p a.u) := by
  refine ⟨?_,a.small.trans (by decide),by change (0 : K[X]).natDegree ≤ 2; simp,?_⟩
  · rw [norm_formula]
    change Associated (a.u ^ 2 - p * (0:K[X]) ^ 2) (a.u * a.u * 1)
    simp [sq]
  intro i j k
  apply dvd_mul_of_dvd_left
  rw [← Ideal.mem_span_singleton,← a.product]
  exact Ideal.mul_mem_mul (a.gen_mem i) (a.bar.gen_mem j)

/-- The correction for changing coefficient basis to confluent evaluation. -/
def delta (A : Divisor) (P : Pt) : L :=
  (A.map fun Q => if P.1 = Q.1 then 2 * P.2 else P.1 - Q.1).prod / (2 * P.2)

theorem delta_fixed (a : ℕ → Pair p) : Equivariant (delta (divisor a)) := by
  intro σ P
  unfold delta
  rw [map_div₀,map_multiset_prod,map_mul,map_ofNat,Multiset.map_map]
  congr 1
  conv_lhs => rw [← fixed a σ,Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro Q _
  simp only [Function.comp_apply,act,EmbeddingLike.apply_eq_iff_eq]
  split <;> simp_all [map_ofNat]

theorem vanish_all (a : ℕ → Pair p) {f : Pt → L} (h : Equivariant f) :
    project (((divisor a).map fun P => value (f P)).sum) = 0 := by
  let g (P : Pt) := if f P = 0 then (1 : L) else f P
  have hg : Equivariant g := by
    intro σ P
    simp only [g,h σ P,map_eq_zero_iff _ σ.injective]
    split <;> simp
  have he (P : Pt) : value (f P) = value (g P) := by
    unfold g
    split
    · rename_i e
      rw [e]
      apply Additive.toMul.injective
      funext W
      apply Units.ext
      change (level W 0).val = (level W 1).val
      rw [level_val W one_ne_zero,map_one]
      simp [level]
    rfl
  simp_rw [he]
  exact vanish a hg (by intro P _; unfold g; split <;> simp_all)

def curve (p : K[X]) : L[X] := p.map (liftF.comp (ground K))

def onCurve (p : K[X]) (P : Pt) := P.2 ≠ 0 ∧ P.2^2 = (curve p).eval P.1

/-- Numerators of iterated derivatives for the parameter with
first term (x-x₀)/(2y₀). Factorials are ground constants. -/
def iter (f : L[X]) : ℕ → L[X] × L[X] → L[X] × L[X]
  | 0, u => u
  | n+1, u =>
    let v := iter f n u
    (2*f*derivative v.2 + derivative f*v.2, 2*derivative v.1)

def test (f : L[X]) (u : L[X] × L[X]) (P : Pt) (k : ℕ) :=
  (iter f k u).1.eval P.1 + P.2 * (iter f k u).2.eval P.1

def orderAt (f : L[X]) (u : L[X] × L[X]) (P : Pt) (k : ℕ) :=
  test f u P k ≠ 0 ∧ ∀ i < k, test f u P i = 0

def invariant (u : L[X]) : Prop := ∀ σ : Aut, u.map σ.toRingEquiv.toRingHom = u

structure Cut (p : K[X]) (A : Divisor) where
  u : L[X] × L[X]
  left : invariant u.1
  right : invariant u.2
  deg : max (2 * u.1.natDegree) (if u.2 = 0 then 0 else 11 + 2 * u.2.natDegree) = A.card
  norm : Associated (u.1^2 - curve p * u.2^2) ((A.map fun P => X - C P.1).prod)
  valid : ∀ Q ∈ A, onCurve p Q
  ord : ∀ P, onCurve p P → orderAt (curve p) u P (A.count P)

def top (u : L[X] × L[X]) : L :=
  if u.2 = 0 ∨ 11 + 2 * u.2.natDegree < 2 * u.1.natDegree then u.1.leadingCoeff
  else u.2.leadingCoeff

def factor {A : Divisor} (z : Cut p A) (P : Pt) :=
  test (curve p) z.u P (A.count P) / top z.u

def DetLaw (p : K[X]) : Prop :=
  ∀ a : ℕ → Pair p, 2 • peak (points (detRows ∘ a)) -
    (16 - (first a).natDegree) • mass (divisor a) =
    total (divisor a) (divisor a) - ((divisor a).map fun P => value (delta (divisor a) P)).sum

def CutLaw (p : K[X]) : Prop :=
  ∀ (a b c : ℕ → Pair p) (s : ℕ → Coord p),
    (∀ n, (a n).Section (b n) (c n) (s n)) →
      Nonempty (Cut p (divisor a + divisor b + divisor c))

def LocalLaw (p : K[X]) : Prop :=
  ∀ (A : Divisor) (z : Cut p A) (P : Pt), onCurve p P →
    atPoint A P = value (factor z P)

end F711.HeightData.Geo
end

noncomputable section
namespace F711.HeightData.Geo
open Valuative Polynomial
open scoped Classical

variable {p : K[X]}

theorem invariant_curve (p : K[X]) : invariant (curve p) := by
  intro σ
  rw [curve,map_map]
  congr 1
  apply RingHom.ext
  intro x
  exact σ.commutes _

theorem invariant_iter {A : Divisor} (z : Cut p A) (k : ℕ) :
    invariant (iter (curve p) k z.u).1 ∧ invariant (iter (curve p) k z.u).2 := by
  induction k with
  | zero => exact ⟨z.left,z.right⟩
  | succ k ih =>
    constructor <;> intro σ <;>
      simp only [iter,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_ofNat,
        ← derivative_map,ih.1 σ,ih.2 σ,invariant_curve p σ]

theorem factor_fixed {A : Divisor} (z : Cut p A) (ha : ∀ σ, A.map (act σ) = A) :
    Equivariant (factor z) := by
  intro σ P
  have hi : Function.Injective (act σ) := by
    intro X Y h
    exact Prod.ext (σ.injective (congrArg Prod.fst h)) (σ.injective (congrArg Prod.snd h))
  have hc := Multiset.count_map_eq_count' (act σ) A hi P
  rw [ha] at hc
  let f := σ.toRingEquiv.toRingHom
  have hv {q : L[X]} (h : invariant q) : q.eval (σ P.1) = σ (q.eval P.1) := by
    have e := eval_map_apply (p := q) f P.1
    rw [show q.map f = q from h σ] at e
    exact e
  have hl {q : L[X]} (h : invariant q) : σ q.leadingCoeff = q.leadingCoeff := by
    have e := leadingCoeff_map_of_injective f.injective q
    rw [show q.map f = q from h σ] at e
    exact e.symm
  have ht : σ (top z.u) = top z.u := by
    unfold top
    split
    · exact hl z.left
    exact hl z.right
  rw [factor,factor,hc,map_div₀,ht,test,test,map_add,map_mul]
  apply congrArg (· / top z.u)
  exact congrArg₂ (· + ·) (hv (invariant_iter z _).1)
    (congrArg (σ P.2 * ·) (hv (invariant_iter z _).2))

theorem total_add (A B E : Divisor) : total (A+B) E = total A E + total B E := by
  unfold total atPoint
  simp only [Multiset.map_add,Multiset.sum_add,Multiset.sum_map_add]

theorem principal_pair (hc : CutLaw p) (hl : LocalLaw p) (a b c e : ℕ → Pair p)
    (s : ℕ → Coord p) (hs : ∀ n, (a n).Section (b n) (c n) (s n)) :
    pairing a e + pairing b e + pairing c e = 0 := by
  obtain ⟨z⟩ := hc a b c s hs
  obtain ⟨r⟩ := hc e (Pair.bar ∘ e) (fun _ => empty p) (fun n => Descent.base p (e n).u)
    (fun n => bar_section (e n))
  have H := vanish_all e (factor_fixed z (by
    intro σ
    rw [Multiset.map_add,Multiset.map_add,fixed,fixed,fixed]))
  have he : total (divisor a + divisor b + divisor c) (divisor e) =
      ((divisor e).map fun P => value (factor z P)).sum := by
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro P hP
    exact hl _ z P (r.valid P (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hP)))))
  rw [← he,total_add,total_add,map_add,map_add] at H
  exact H

theorem negate_pair (hc : CutLaw p) (hl : LocalLaw p) (a e : ℕ → Pair p) :
    pairing (Pair.bar ∘ a) e = -pairing a e := by
  have H := principal_pair hc hl a (Pair.bar ∘ a) (fun _ => empty p) e
    (fun n => Descent.base p (a n).u) (fun n => bar_section (a n))
  have h : pairing (fun _ => empty p) e = 0 := by
    rw [pairing,empty_divisor,total_comm,total,Multiset.map_zero,Multiset.sum_zero,map_zero]
  rw [h,add_zero,add_comm] at H
  exact eq_neg_of_add_eq_zero_left H

theorem weight_eq (hd : DetLaw p) (a : ℕ → Pair p) : weight a = pairing a a := by
  have he := congrArg project (hd a)
  rw [map_sub,map_sub,map_nsmul,map_nsmul,vanish_all a (delta_fixed a),sub_zero] at he
  rw [weight,powers_cost]
  exact he

theorem comparison (hd : DetLaw p) (hc : CutLaw p) (hl : LocalLaw p) :
    LocalComparison p := by
  intro w
  let a := Frame.a ∘ w
  let b := Frame.b ∘ w
  let c := Frame.c ∘ w
  let d := Frame.d ∘ w
  have h₁ (e : ℕ → Pair p) : pairing c e = pairing a e + pairing b e := by
    have h := principal_pair hc hl a b (Pair.bar ∘ c) e (Frame.s ∘ w) (fun n => (w n).sum)
    rw [negate_pair hc hl,← sub_eq_add_neg] at h
    exact (sub_eq_zero.mp h).symm
  have h₂ (e : ℕ → Pair p) : pairing d e = pairing b e - pairing a e := by
    have h := principal_pair hc hl b (Pair.bar ∘ a) (Pair.bar ∘ d) e (Frame.t ∘ w)
      (fun n => (w n).diff)
    rw [negate_pair hc hl,negate_pair hc hl,← sub_eq_add_neg,← sub_eq_add_neg] at h
    exact (sub_eq_zero.mp h).symm
  have hx (n : ℕ) : Frame.lhs (w n) ≠ 0 :=
    Frame.join_ne (Frame.join_ne (Frame.power_ne (a n).minors_ne 4) (Frame.power_ne (b n).minors_ne 4))
      (Frame.join_ne (c n).powers_ne (d n).powers_ne)
  have hy (n : ℕ) : Frame.rhs (w n) ≠ 0 :=
    Frame.join_ne (Frame.join_ne (Frame.power_ne (c n).minors_ne 2) (Frame.power_ne (d n).minors_ne 2))
      (Frame.join_ne (Frame.power_ne (a n).powers_ne 2) (Frame.power_ne (b n).powers_ne 2))
  apply compare (seq_ne hx) (seq_ne hy)
  change cost (Frame.lhs ∘ w) = cost (Frame.rhs ∘ w)
  rw [← sub_eq_zero,defect,weight_eq hd,weight_eq hd,weight_eq hd,weight_eq hd]
  change 2 • pairing a a + 2 • pairing b b - pairing c c - pairing d d = 0
  rw [h₁ c,h₂ d,pairing_comm a c,pairing_comm b c,pairing_comm b d,pairing_comm a d,
    h₁ a,h₁ b,h₂ b,h₂ a]
  abel

theorem models_of_laws
    (hd : ∀ q : K[X], Irreducible q → q.natDegree = 11 → DetLaw q)
    (hc : ∀ q : K[X], Irreducible q → q.natDegree = 11 → CutLaw q)
    (hl : ∀ q : K[X], Irreducible q → q.natDegree = 11 → LocalLaw q) :
    Nonempty (Model c3) ∧ Nonempty (Model d0) ∧ Nonempty (Model d4) := by
  have H (q : K[X]) (hq : Irreducible q) (hn : q.natDegree = 11) :=
    comparison (hd q hq hn) (hc q hq hn) (hl q hq hn)
  exact models_of_local (H c3 Descent.c3_irreducible Descent.c3_degree)
    (H d0 Descent.d0_irreducible D0.d0_degree) (H d4 Descent.d4_irreducible D4.degree)

end F711.HeightData.Geo
end
