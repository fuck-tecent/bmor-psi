import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.DenseEmbedding
import Mathlib.Algebra.Module.Hom
import Mathlib.Tactic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

section

namespace OddLogChowla

open Function Set
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]

/-- A lift in the actual pair subgroup, modulo the algebraic commutator
of the group. The two coordinate errors may be different. -/
def HasHorizontalPairLifts (S : Subgroup (G × G)) (p q : ℕ) : Prop :=
  ∀ x : G, ∃ z ∈ S, Group.Abelianization.of z.1 = Group.Abelianization.of (x^p) ∧
    Group.Abelianization.of z.2 = Group.Abelianization.of (x^q)

theorem horizontalPairLifts_of_generators (S : Subgroup (G × G)) (p q : ℕ) (E : Set G)
    (hE : Subgroup.closure E = ⊤) (hlift : ∀ x ∈ E, ∃ z ∈ S,
      Group.Abelianization.of z.1 = Group.Abelianization.of (x^p) ∧
      Group.Abelianization.of z.2 = Group.Abelianization.of (x^q)) : HasHorizontalPairLifts S p q := by
  let π : G →* Group.Abelianization G := Group.Abelianization.of
  let diag := ((powMonoidHom p).prod (powMonoidHom q)).comp π
  let K := (S.map (π.prodMap π)).comap diag
  have hgen : E ⊆ K := by
    intro x hx
    obtain ⟨z,hz,hp,hq⟩ := hlift x hx
    exact ⟨z,hz,Prod.ext (hp.trans (map_pow π _ _)) (hq.trans (map_pow π _ _))⟩
  have htop : ⊤ ≤ K := by rw [←hE]; exact (Subgroup.closure_le K).mpr hgen
  intro x
  obtain ⟨z,hz,he⟩ := htop (Subgroup.mem_top x)
  exact ⟨z,hz,(congrArg Prod.fst he).trans (map_pow π _ _).symm,(congrArg Prod.snd he).trans (map_pow π _ _).symm⟩

theorem HasHorizontalPairLifts.map {S : Subgroup (G × G)} {p q : ℕ} (h : HasHorizontalPairLifts S p q)
    (f : G →* H) (hf : Surjective f) : HasHorizontalPairLifts (S.map (f.prodMap f)) p q := by
  intro y
  obtain ⟨x,rfl⟩ := hf y
  obtain ⟨z,hz,hp,hq⟩ := h x
  refine ⟨(f z.1,f z.2),⟨z,hz,rfl⟩,?_,?_⟩
  · simpa only [Group.Abelianization.map_of,map_pow] using congrArg (Group.Abelianization.map f) hp
  · simpa only [Group.Abelianization.map_of,map_pow] using congrArg (Group.Abelianization.map f) hq

/-- In the penultimate lower central subgroup the commutator with a fixed
element defines a homomorphism of the other argument into the center. -/
def centralBracketHom (a : G) (h : ∀ b : G, ⁅a,b⁆ ∈ Subgroup.center G) : G →* Subgroup.center G where
  toFun b := ⟨⁅a,b⁆,h b⟩
  map_one' := Subtype.ext (commutatorElement_one_right a)
  map_mul' b c := by
    apply Subtype.ext
    change ⁅a,b*c⁆ = ⁅a,b⁆ * ⁅a,c⁆
    calc
      ⁅a,b*c⁆ = ⁅a,b⁆ * (b * ⁅a,c⁆ * b⁻¹) := by rw [commutatorElement_mul_right_eq_mul_conj]; simp only [mul_assoc]
      _ = ⁅a,b⁆ * ⁅a,c⁆ := by rw [Subgroup.mem_center_iff.mp (h c) b,mul_inv_cancel_right]

/-- A central error in the first argument disappears. A horizontal
equality is sufficient in the second argument because the bracket
homomorphism factors through the group's abelianization. -/
theorem terminal_bracket_of_lifts {x a y b : G} (hx : x*a⁻¹ ∈ Subgroup.center G)
    (ha : ∀ t : G, ⁅a,t⁆ ∈ Subgroup.center G)
    (hy : Group.Abelianization.of y = Group.Abelianization.of b) : ⁅x,y⁆ = ⁅a,b⁆ := by
  let u := x*a⁻¹
  have hu : u ∈ Subgroup.center G := hx
  have hc (t : G) : Commute t u := Subgroup.mem_center_iff.mp hu t
  have h₁ : ⁅x,y⁆ = ⁅a,y⁆ := by
    calc
      ⁅x,y⁆ = ⁅u*a,y⁆ := by rw [show u*a = x from inv_mul_cancel_right _ _]
      _ = ⁅a,y⁆ := by rw [commutatorElement_mul_left_eq_conj_mul,(hc _).symm.eq,mul_inv_cancel_right,
        (hc y).symm.commutator_eq,mul_one]
  let F := centralBracketHom a ha
  have h₂ := congrArg (Group.Abelianization.lift F) hy
  rw [Group.Abelianization.lift_apply_of,Group.Abelianization.lift_apply_of] at h₂
  exact h₁.trans (congrArg Subtype.val h₂)

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function
open scoped commutatorElement

variable {G H ι : Type*} [Group G] [Group H]

/-- Left-nested commutator, with the newest bracket at slot zero. -/
def lowerBracketWord : (n : ℕ) → (Fin (n+1) → G) → G
  | 0, f => f 0
  | n+1, f => ⁅lowerBracketWord n (fun i => f i.succ),f 0⁆

theorem map_lowerBracketWord (p : G →* H) (n : ℕ) (f : Fin (n+1) → G) :
    p (lowerBracketWord n f) = lowerBracketWord n (p ∘ f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [lowerBracketWord,map_commutatorElement,ih,comp_def]

theorem lowerBracketWord_mem (S : Subgroup G) (n : ℕ) (f : Fin (n+1) → G) (h : ∀ i, f i ∈ S) :
    lowerBracketWord n f ∈ S.lowerCentralSeries n := by
  induction n with
  | zero => exact h 0
  | succ n ih => exact Subgroup.commutator_mem_commutator (ih _ (fun i => h i.succ)) (h 0)

private theorem generates_image (f : ι → G) (h : Subgroup.closure (range f) = ⊤) (p : G →* H) (hp : Surjective p) :
    Subgroup.closure (range (p ∘ f)) = ⊤ := by
  rw [Set.range_comp,←MonoidHom.map_closure,h,Subgroup.map_top,MonoidHom.range_eq_top.mpr hp]

/-- Vanishing on words in the original letters gives nilpotence of the
whole generated group. At each step shorter words commute with every
generator, so one may quotient by the actual center. -/
theorem lowerCentral_eq_bot_of_generator_words (n : ℕ) (f : ι → G) (hf : Subgroup.closure (range f) = ⊤)
    (hw : ∀ t : Fin (n+1) → ι, lowerBracketWord n (f ∘ t) = 1) : (⊤ : Subgroup G).lowerCentralSeries n = ⊥ := by
  induction n generalizing G with
  | zero =>
    rw [Subgroup.lowerCentralSeries_zero,← hf]
    apply bot_unique
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact hw (fun _ => i)
  | succ n ih =>
    let Z := Subgroup.center G
    let p := QuotientGroup.mk' Z
    have hz (t : Fin (n+1) → ι) : lowerBracketWord n (f ∘ t) ∈ Z := by
      let v := lowerBracketWord n (f ∘ t)
      have hle : ⊤ ≤ Subgroup.centralizer {v} := by
        rw [←hf]
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨i,rfl⟩
        apply Subgroup.mem_centralizer_iff_commutator_eq_one.mpr
        rintro _ rfl
        simpa only [v,lowerBracketWord,comp_def,Fin.cons_zero,Fin.cons_succ] using hw (Fin.cons i t)
      exact Subgroup.mem_center_iff.mpr fun g => (Subgroup.mem_centralizer_singleton_iff.mp (hle (Subgroup.mem_top g))).eq
    have hn := ih (p ∘ f) (generates_image f hf p (QuotientGroup.mk'_surjective Z)) (fun t =>
      (map_lowerBracketWord p n (f ∘ t)).symm.trans ((QuotientGroup.eq_one_iff _).mpr (hz t)))
    apply Subgroup.lowerCentralSeries_succ_eq_bot
    change (⊤ : Subgroup G).lowerCentralSeries n ≤ Z
    rw [← QuotientGroup.ker_mk' Z,←Subgroup.map_eq_bot_iff,Subgroup.map_lowerCentralSeries,Subgroup.map_top,
      MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective Z)]
    exact hn

/-- In the last nonzero layer, the words in the actual generating
letters generate the entire layer as a subgroup, before any closure
in a topology. -/
theorem terminal_lowerCentral_generated_by_words (n : ℕ) (f : ι → G) (hf : Subgroup.closure (range f) = ⊤)
    (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥) :
    (⊤ : Subgroup G).lowerCentralSeries n = Subgroup.closure (range (fun t : Fin (n+1) → ι => lowerBracketWord n (f ∘ t))) := by
  let K := Subgroup.closure (range (fun t : Fin (n+1) → ι => lowerBracketWord n (f ∘ t)))
  have hK : K ≤ (⊤ : Subgroup G).lowerCentralSeries n := (Subgroup.closure_le _).mpr (by
    rintro _ ⟨t,rfl⟩
    exact lowerBracketWord_mem ⊤ n _ (fun _ => Subgroup.mem_top _))
  let : K.Normal := Subgroup.normal_of_le_center (hK.trans (Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hn))
  let p := QuotientGroup.mk' K
  have hv := lowerCentral_eq_bot_of_generator_words n (p ∘ f) (generates_image f hf p (QuotientGroup.mk'_surjective K))
    (fun t => (map_lowerBracketWord p n (f ∘ t)).symm.trans ((QuotientGroup.eq_one_iff _).mpr (show lowerBracketWord n (f ∘ t) ∈ K from Subgroup.subset_closure (mem_range_self t))))
  refine le_antisymm ?_ hK
  change (⊤ : Subgroup G).lowerCentralSeries n ≤ K
  rw [← QuotientGroup.ker_mk' K,←Subgroup.map_eq_bot_iff,Subgroup.map_lowerCentralSeries,Subgroup.map_top,
    MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective K)]
  exact hv

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Independent integer dilation of the generator slots multiplies a
last-layer commutator by the product of the dilation exponents. -/
theorem lowerBracketWord_powers (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥)
    (f : Fin (n+1) → G) (m : Fin (n+1) → ℕ) :
    lowerBracketWord n (fun i => f i^m i) = (lowerBracketWord n f)^(∏ i, m i) := by
  induction n generalizing G with
  | zero => simp [lowerBracketWord]
  | succ n ih =>
    let C := (⊤ : Subgroup G).lowerCentralSeries (n+1)
    let p := QuotientGroup.mk' C
    have hC : C ≤ Subgroup.center G := Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hn
    have hmap : ((⊤ : Subgroup G).lowerCentralSeries (n+1)).map p = (⊤ : Subgroup (G ⧸ C)).lowerCentralSeries (n+1) := by
      rw [Subgroup.map_lowerCentralSeries,Subgroup.map_top,MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective C)]
    have hnil : (⊤ : Subgroup (G ⧸ C)).lowerCentralSeries (n+1) = ⊥ := by
      rw [←hmap,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
    let x := lowerBracketWord n (fun i => f i.succ)
    let y := lowerBracketWord n (fun i => f i.succ^m i.succ)
    let k := ∏ i : Fin (n+1), m i.succ
    have hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries n := lowerBracketWord_mem ⊤ n _ (fun _ => Subgroup.mem_top _)
    have hxy : p y = p (x^k) := by
      change p (lowerBracketWord n _) = p ((lowerBracketWord n _)^k)
      simp only [map_lowerBracketWord,map_pow,comp_def]
      exact ih hnil (fun i => p (f i.succ)) (fun i => m i.succ)
    have hc {v : G} (hv : v ∈ (⊤ : Subgroup G).lowerCentralSeries n) (z : G) : ⁅v,z⁆ ∈ Subgroup.center G :=
      hC (Subgroup.commutator_mem_commutator hv (Subgroup.mem_top z))
    have hbr : ⁅y,f 0^m 0⁆ = ⁅x^k,f 0^m 0⁆ :=
      terminal_bracket_of_lifts (hC (show y*(x^k)⁻¹ ∈ C by simpa only [div_eq_mul_inv] using QuotientGroup.eq_iff_div_mem.mp hxy))
        (hc (((⊤ : Subgroup G).lowerCentralSeries n).pow_mem hx k)) rfl
    change ⁅y,f 0^m 0⁆ = ⁅x,f 0⁆ ^ (∏ i, m i)
    rw [hbr,←(show Commute (f 0) ⁅x^k,f 0⁆ from Subgroup.mem_center_iff.mp
      (hc (((⊤ : Subgroup G).lowerCentralSeries n).pow_mem hx k) (f 0)) (f 0)).commutatorElement_pow_right,
      ←(show Commute x ⁅x,f 0⁆ from Subgroup.mem_center_iff.mp (hc hx (f 0)) x).commutatorElement_pow_left,
      ←pow_mul,Fin.prod_univ_succ]
    rw [Nat.mul_comm k]

theorem lowerBracketWord_repeated (n : ℕ) (g : G) :
    lowerBracketWord (n+1) (fun _ => g) = 1 := by
  induction n with
  | zero => exact commutatorElement_self g
  | succ n ih => change ⁅lowerBracketWord (n+1) (fun _ => g),g⁆ = 1; rw [ih,commutatorElement_one_left]

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Each slot of an iterated commutator is multiplicative in the last
nonzero degree, even when the original group is nonabelian. -/
theorem lowerBracketWord_mul_coordinate (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥)
    (f : Fin (n+1) → G) (i : Fin (n+1)) (x y : G) :
    lowerBracketWord n (update f i (x*y)) =
      lowerBracketWord n (update f i x) * lowerBracketWord n (update f i y) := by
  induction n generalizing G with
  | zero =>
    have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
    simp [hi,lowerBracketWord]
  | succ n ih =>
    let C := (⊤ : Subgroup G).lowerCentralSeries (n+1)
    let p := QuotientGroup.mk' C
    have hC : C ≤ Subgroup.center G := Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hn
    have hc {v : G} (hv : v ∈ (⊤ : Subgroup G).lowerCentralSeries n) (b : G) : ⁅v,b⁆ ∈ Subgroup.center G :=
      hC (Subgroup.commutator_mem_commutator hv (Subgroup.mem_top b))
    let t := fun j : Fin (n+1) => f j.succ
    have hw (u : Fin (n+1) → G) : lowerBracketWord n u ∈ (⊤ : Subgroup G).lowerCentralSeries n :=
      lowerBracketWord_mem ⊤ n u (fun j => Subgroup.mem_top (u j))
    cases i using Fin.cases with
    | zero =>
      have ht (z : G) : (fun j : Fin (n+1) => update f 0 z j.succ) = t :=
        funext fun j => update_of_ne (Fin.succ_ne_zero j) _ _
      simp only [lowerBracketWord,update_self,ht]
      exact congrArg Subtype.val ((centralBracketHom (lowerBracketWord n t) (hc (hw t))).map_mul x y)
    | succ i =>
      have hmap : ((⊤ : Subgroup G).lowerCentralSeries (n+1)).map p = (⊤ : Subgroup (G ⧸ C)).lowerCentralSeries (n+1) := by
        rw [Subgroup.map_lowerCentralSeries,Subgroup.map_top,MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective C)]
      have hnil : (⊤ : Subgroup (G ⧸ C)).lowerCentralSeries (n+1) = ⊥ := by
        rw [←hmap,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
      let v (z : G) := lowerBracketWord n (update t i z)
      have hv (z : G) : p (v z) = lowerBracketWord n (update (p ∘ t) i (p z)) := by
        rw [show v z = lowerBracketWord n (update t i z) from rfl,map_lowerBracketWord,comp_update]
      have he : p (v (x*y)) = p (v x*v y) := by
        rw [hv,map_mul,map_mul p,hv,hv]
        exact ih hnil (p ∘ t) i (p x) (p y)
      have hd : v (x*y) * (v x*v y)⁻¹ ∈ C := by
        simpa only [div_eq_mul_inv] using QuotientGroup.eq_iff_div_mem.mp he
      have hb := terminal_bracket_of_lifts (hC hd)
        (hc (((⊤ : Subgroup G).lowerCentralSeries n).mul_mem (hw (update t i x)) (hw (update t i y)))) (y := f 0) (b := f 0) rfl
      have hs (z : G) : (fun j : Fin (n+1) => update f i.succ z j.succ) = update t i z :=
        update_comp_eq_of_injective' f (Fin.succ_injective _) i z
      simp only [lowerBracketWord,hs,update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
      change ⁅v (x*y),f 0⁆ = ⁅v x,f 0⁆ * ⁅v y,f 0⁆
      rw [hb,commutatorElement_mul_left_eq_conj_mul,Subgroup.mem_center_iff.mp (hc (hw (update t i y)) (f 0)) (v x),
        mul_inv_cancel_right]
      exact (Subgroup.mem_center_iff.mp (hc (hw (update t i x)) (f 0)) ⁅v y,f 0⁆)

/-- The one-coordinate commutator homomorphism. -/
def lowerBracketCoordinate (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥)
    (f : Fin (n+1) → G) (i : Fin (n+1)) : G →* G where
  toFun x := lowerBracketWord n (update f i x)
  map_mul' := lowerBracketWord_mul_coordinate n hn f i
  map_one' := by
    have h := lowerBracketWord_mul_coordinate n hn f i 1 1
    rw [one_mul] at h
    exact (mul_eq_left.mp h.symm)

variable [TopologicalSpace G] [IsTopologicalGroup G] {X : Type*} [TopologicalSpace X]

/-- A commutator word on a family of continuous curves is continuous. -/
theorem continuous_lowerBracketWord (n : ℕ) (f : Fin (n+1) → X → G) (h : ∀ i, Continuous (f i)) :
    Continuous (fun x => lowerBracketWord n (fun i => f i x)) := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    let v := fun x => lowerBracketWord n (fun i => f i.succ x)
    have hv : Continuous v := ih _ (fun i => h i.succ)
    change Continuous (fun x => v x * f 0 x * (v x)⁻¹ * (f 0 x)⁻¹)
    exact ((hv.mul (h 0)).mul hv.inv).mul (h 0).inv

theorem continuous_lowerBracketCoordinate (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥)
    (f : Fin (n+1) → G) (i : Fin (n+1)) : Continuous (lowerBracketCoordinate n hn f i) := by
  apply continuous_lowerBracketWord n (fun j x => update f i x j)
  intro j
  by_cases h : j = i
  · subst j
    simp only [update_self]
    exact continuous_id
  · simp only [update_of_ne h]
    exact continuous_const

end OddLogChowla

end

section

namespace OddLogChowla

open Function

/-- Separate continuity and the transfer of integer factors between
two real parameters imply the same transfer for all real factors. -/
theorem real_balance_of_integer_balance {X : Type*} [TopologicalSpace X] [T2Space X] (f : ℝ → ℝ → X)
    (hl : ∀ y, Continuous fun x => f x y) (hr : ∀ x, Continuous (f x))
    (hint : ∀ (k : ℤ) (v w : ℝ), f ((k:ℝ)*v) w = f v ((k:ℝ)*w)) (x y t : ℝ) :
    f (t*x) y = f x (t*y) := by
  have hq (q : ℚ) : f ((q:ℝ)*x) y = f x ((q:ℝ)*y) := by
    let n : ℝ := q.den
    have hn : n ≠ 0 := by
      change (q.den : ℝ) ≠ 0
      exact_mod_cast q.den_nz
    have hden (v : ℝ) : n*(v/n) = v := by field_simp
    have hdiv (w : ℝ) : f (x/n) w = f x (w/n) := by
      calc
        _ = f (x/n) (n*(w/n)) := congrArg (f (x/n)) (hden w).symm
        _ = f (n*(x/n)) (w/n) := by simpa only [Int.cast_natCast,n] using (hint (q.den:ℤ) (x/n) (w/n)).symm
        _ = _ := by rw [hden]
    have hmul (v : ℝ) : (q:ℝ)*v = (q.num:ℝ)*(v/n) := by rw [Rat.cast_def]; ring
    rw [hmul,hmul,hint q.num,hdiv]
    ring_nf
  have he : (fun r : ℝ => f (r*x) y) = (fun r : ℝ => f x (r*y)) :=
    Rat.denseRange_cast.equalizer ((hl y).comp (continuous_id.mul continuous_const))
      ((hr x).comp (continuous_id.mul continuous_const)) (funext hq)
  exact congrFun he t

variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [T2Space A]

/-- Real scalars may move between two separately continuous additive
slots even if the target has torsion, as in a compact central quotient. -/
theorem real_biadditive_balance (f : ℝ →+ ℝ →+ A) (hl : ∀ y, Continuous fun x => f x y)
    (hr : ∀ x, Continuous (f x)) (x y t : ℝ) : f (t*x) y = f x (t*y) :=
  real_balance_of_integer_balance (fun v w => f v w) hl hr (fun k v w => by
    simp only [← zsmul_eq_mul,map_zsmul,AddMonoidHom.zsmul_apply]) x y t

/-- Every continuous biadditive pair of real parameters on a central
layer can be replaced by a single real parameter and one unit endpoint. -/
theorem real_biadditive_product (f : ℝ →+ ℝ →+ A) (hl : ∀ y, Continuous fun x => f x y)
    (hr : ∀ x, Continuous (f x)) (x y : ℝ) : f x y = f (x*y) 1 := by
  simpa only [mul_one,mul_comm y x] using (real_biadditive_balance f hl hr x 1 y).symm

end OddLogChowla

end

section

namespace OddLogChowla

open Set Function

variable {G ι : Type*} [Group G] [TopologicalSpace G] [T2Space G] [DecidableEq ι]

/-- Varying this coordinate alone gives a continuous one-parameter group. -/
def IsRealFlowCoordinate (F : (ι → ℝ) → G) (i : ι) : Prop :=
  ∀ t, ∃ h : Multiplicative ℝ →* G, Continuous (fun x : ℝ => h (Multiplicative.ofAdd x)) ∧
    ∀ x, F (update t i x) = h (Multiplicative.ofAdd x)

/-- The parameters at two different real homomorphism coordinates can
be multiplied together into either one. -/
theorem merge_real_flow_coordinates (F : (ι → ℝ) → G) (i j : ι) (hij : i ≠ j)
    (hi : IsRealFlowCoordinate F i) (hj : IsRealFlowCoordinate F j) (t : ι → ℝ) :
    F t = F (update (update t j 1) i (t i*t j)) := by
  let B (x y : ℝ) := F (update (update t j y) i x)
  have hleft (y : ℝ) : ∃ h : Multiplicative ℝ →* G, Continuous (fun x : ℝ => h (Multiplicative.ofAdd x)) ∧
      ∀ x, B x y = h (Multiplicative.ofAdd x) := hi (update t j y)
  have hright (x : ℝ) : ∃ h : Multiplicative ℝ →* G, Continuous (fun y : ℝ => h (Multiplicative.ofAdd y)) ∧
      ∀ y, B x y = h (Multiplicative.ofAdd y) := by
    obtain ⟨h,hc,he⟩ := hj (update t i x)
    exact ⟨h,hc,fun y => (congrArg F (update_comm hij.symm y x t)).trans (he y)⟩
  have hl (y : ℝ) : Continuous (fun x => B x y) := by
    obtain ⟨h,hc,he⟩ := hleft y
    rwa [funext he]
  have hr (x : ℝ) : Continuous (B x) := by
    obtain ⟨h,hc,he⟩ := hright x
    rwa [funext he]
  have hint (k : ℤ) (x y : ℝ) : B ((k:ℝ)*x) y = B x ((k:ℝ)*y) := by
    obtain ⟨a,_,ha⟩ := hleft y
    obtain ⟨b,_,hb⟩ := hright x
    rw [ha,hb,← zsmul_eq_mul,← zsmul_eq_mul,ofAdd_zsmul,ofAdd_zsmul,map_zpow,map_zpow,←ha,←hb]
  have he := real_balance_of_integer_balance B hl hr hint (t i) 1 (t j)
  rw [mul_one,mul_comm (t j)] at he
  have heval : B (t i) (t j) = F t := by simp only [B,update_eq_self]
  exact heval.symm.trans he.symm

/-- A word in finitely many real coordinates and any number of fixed
letters takes every value on a single coordinate curve, after putting
the other real coordinates at their unit endpoints. -/
theorem finite_flow_coordinate_range [Fintype ι] (F : (ι → ℝ) → G) (i : ι) (hi : IsRealFlowCoordinate F i)
    (h : ∀ j, IsRealFlowCoordinate F j ∨ ∀ t x, F (update t j x) = F t) (t : ι → ℝ) :
    ∃ x : ℝ, F t = F (update (fun _ => 1) i x) := by
  have step (v : ι → ℝ) (j : ι) (hji : j ≠ i) :
      ∃ y, F v = F (update (update v j 1) i y) := by
    rcases h j with ha | hb
    · exact ⟨v i*v j,merge_real_flow_coordinates F i j hji.symm hi ha v⟩
    · refine ⟨v i,?_⟩
      have he : v i = update v j 1 i := (update_of_ne hji.symm _ _).symm
      rw [he,update_eq_self,hb]
  have loop (s : Finset ι) : ∀ v : ι → ℝ, (∀ j, j ≠ i → j ∉ s → v j = 1) →
      ∃ x, F v = F (update (fun _ => 1) i x) := by
    induction s using Finset.induction_on with
    | empty =>
      intro v hv
      exact ⟨v i,congrArg F (eq_update_iff.mpr ⟨rfl,fun j hj => hv j hj (Finset.notMem_empty j)⟩)⟩
    | insert j s hjs ih =>
      intro v hv
      by_cases hji : j = i
      · subst j
        exact ih v (fun k hk hks => hv k hk (by simpa only [Finset.mem_insert,not_or] using And.intro hk hks))
      · obtain ⟨y,hy⟩ := step v j hji
        let w := update (update v j 1) i y
        obtain ⟨x,hx⟩ := ih w (by
          intro k hki hks
          rw [show w k = update v j 1 k from update_of_ne hki _ _]
          by_cases hkj : k = j
          · subst k; exact update_self _ _ _
          · rw [update_of_ne hkj]
            exact hv k hki (by simpa only [Finset.mem_insert,not_or] using And.intro hkj hks))
        exact ⟨x,hy.trans hx⟩
  exact loop Finset.univ t (fun j _ hj => (hj (Finset.mem_univ j)).elim)

end OddLogChowla

end

section

namespace OddLogChowla

open Function Set

variable {G Q : Type*} [Group G] [Group Q] {d : ℕ}

def latticeWordLetter (a : G) (u : Fin d → Multiplicative ℝ →* G) : Option (Fin d) → ℝ → G
  | none, _ => a
  | some k, t => u k (Multiplicative.ofAdd t)

def latticeWordValue (n : ℕ) (a : G) (u : Fin d → Multiplicative ℝ →* G) (s : Fin (n+1) → Option (Fin d))
    (t : Fin (n+1) → ℝ) : G := lowerBracketWord n (fun k => latticeWordLetter a u (s k) (t k))

/-- A lifted curve has a single moving real letter and unit endpoints
at the other letters. A designated fixed slot gives the identity curve. -/
def latticeWordAxis (n : ℕ) (a : G) (u : Fin d → Multiplicative ℝ →* G) (s : Fin (n+1) → Option (Fin d))
    (i : Fin (n+1)) (x : ℝ) : G :=
  if s i = none then 1 else latticeWordValue n a u s (update (fun _ => 1) i x)

theorem latticeWordAxis_mem (n : ℕ) (a : G) (u : Fin d → Multiplicative ℝ →* G)
    (s : Fin (n+1) → Option (Fin d)) (i : Fin (n+1)) (x : ℝ) :
    latticeWordAxis n a u s i x ∈ (⊤ : Subgroup G).lowerCentralSeries n := by
  unfold latticeWordAxis
  split
  · exact Subgroup.one_mem _
  · exact lowerBracketWord_mem ⊤ n _ (fun j => Subgroup.mem_top _)

theorem latticeWordAxis_endpoint (Λ : Subgroup G) (n : ℕ) (a : G) (ha : a ∈ Λ) (u : Fin d → Multiplicative ℝ →* G)
    (hu : ∀ k, u k (Multiplicative.ofAdd 1) ∈ Λ) (s : Fin (n+1) → Option (Fin d)) (i : Fin (n+1)) :
    latticeWordAxis n a u s i 1 ∈ Λ := by
  unfold latticeWordAxis
  split
  · exact Λ.one_mem
  · have he : update (fun _ : Fin (n+1) => (1:ℝ)) i 1 = (fun _ => 1) := update_eq_self _ _
    rw [he]
    apply (Λ.lowerCentralSeries_antitone (Nat.zero_le n))
    apply lowerBracketWord_mem
    intro j
    cases s j with
    | none => exact ha
    | some k => exact hu k

theorem map_latticeWordAxis (p : G →* Q) (n : ℕ) (a : G) (u : Fin d → Multiplicative ℝ →* G)
    (s : Fin (n+1) → Option (Fin d)) (i : Fin (n+1)) (x : ℝ) :
    p (latticeWordAxis n a u s i x) = latticeWordAxis n (p a) (fun k => p.comp (u k)) s i x := by
  unfold latticeWordAxis
  split
  · exact map_one _
  · unfold latticeWordValue
    rw [map_lowerBracketWord]
    congr 1
    funext j
    simp only [comp_apply]
    cases s j <;> rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] (a : G) (u : Fin d → Multiplicative ℝ →* G)

theorem continuous_latticeWordAxis (hu : ∀ k, Continuous (u k)) (n : ℕ) (s : Fin (n+1) → Option (Fin d)) (i : Fin (n+1)) :
    Continuous (latticeWordAxis n a u s i) := by
  change Continuous (fun x => latticeWordAxis n a u s i x)
  by_cases hi : s i = none
  · simp only [latticeWordAxis,ite_eq_left hi]
    exact continuous_const
  · simp only [latticeWordAxis,ite_eq_right hi,latticeWordValue]
    apply continuous_lowerBracketWord
    intro j
    cases e : s j with
    | none => exact continuous_const
    | some k =>
      by_cases hj : j = i
      · subst j
        simp only [update_self,latticeWordLetter]
        exact hu k
      · simp only [update_of_ne hj]
        exact continuous_const

theorem latticeWord_flow_coordinate (hu : ∀ k, Continuous (u k)) (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥)
    (s : Fin (n+1) → Option (Fin d)) {i : Fin (n+1)} {k : Fin d} (hi : s i = some k) :
    IsRealFlowCoordinate (latticeWordValue n a u s) i := by
  intro t
  let f (j : Fin (n+1)) := latticeWordLetter a u (s j) (t j)
  let h := (lowerBracketCoordinate n hn f i).comp (u k)
  refine ⟨h,(continuous_lowerBracketCoordinate n hn f i).comp (hu k),?_⟩
  intro x
  change lowerBracketWord n _ = lowerBracketWord n (update f i (u k (Multiplicative.ofAdd x)))
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp only [update_self,hi,latticeWordLetter]
  · simp only [update_of_ne hj,f]

theorem latticeWordAxis_hom (hu : ∀ k, Continuous (u k)) (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries (n+1) = ⊥)
    (s : Fin (n+1) → Option (Fin d)) (i : Fin (n+1)) : ∃ h : Multiplicative ℝ →* G,
    ∀ t, latticeWordAxis n a u s i t = h (Multiplicative.ofAdd t) := by
  cases hi : s i with
  | none => exact ⟨1,fun t => by simp only [latticeWordAxis,hi,ite_true,MonoidHom.one_apply]⟩
  | some k =>
    obtain ⟨h,_,he⟩ := latticeWord_flow_coordinate a u hu n hn s hi (fun _ => 1)
    exact ⟨h,fun t => by simpa only [latticeWordAxis,hi,reduceCtorEq,ite_false] using he t⟩

variable [T2Space G]

/-- The entire last commutator layer is generated by finitely many
one-parameter families of words, for a group generated by finitely
many real flows and one arbitrary discrete generator. -/
theorem terminal_layer_flow_axes (hu : ∀ k, Continuous (u k)) (n : ℕ)
    (hn : (⊤ : Subgroup G).lowerCentralSeries (n+2) = ⊥)
    (hgen : Subgroup.closure (range (fun z : Option (Fin d) × ℝ => latticeWordLetter a u z.1 z.2)) = ⊤) :
    (⊤ : Subgroup G).lowerCentralSeries (n+1) ≤ Subgroup.closure
      (range (fun z : ((Fin (n+2) → Option (Fin d)) × Fin (n+2)) × ℝ => latticeWordAxis (n+1) a u z.1.1 z.1.2 z.2)) := by
  classical
  let v := fun z : Option (Fin d) × ℝ => latticeWordLetter a u z.1 z.2
  rw [terminal_lowerCentral_generated_by_words (n+1) v hgen hn]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨t,rfl⟩
  let s := fun j => (t j).1
  let b := fun j => (t j).2
  let F := latticeWordValue (n+1) a u s
  change F b ∈ _
  by_cases hall : ∀ j, s j = none
  · have hw : (fun j => latticeWordLetter a u (s j) (b j)) = (fun _ => a) := funext fun j => by rw [hall]; rfl
    rw [show F b = lowerBracketWord (n+1) _ from rfl,hw,lowerBracketWord_repeated]
    exact Subgroup.one_mem _
  push Not at hall
  obtain ⟨i,hi⟩ := hall
  have elim (j : Fin (n+2)) : IsRealFlowCoordinate F j ∨ ∀ t x, F (update t j x) = F t := by
    cases hj : s j with
    | some k => exact Or.inl (latticeWord_flow_coordinate a u hu (n+1) hn s hj)
    | none =>
      right
      intro t x
      apply congrArg (lowerBracketWord (n+1))
      funext l
      by_cases hl : l = j
      · subst l; simp only [hj,latticeWordLetter]
      · simp only [update_of_ne hl]
  have hf : IsRealFlowCoordinate F i := by
    cases hj : s i with
    | none => exact (hi hj).elim
    | some k => exact latticeWord_flow_coordinate a u hu (n+1) hn s hj
  obtain ⟨x,hx⟩ := finite_flow_coordinate_range F i hf elim b
  apply Subgroup.subset_closure
  exact ⟨((s,i),x),(show latticeWordAxis (n+1) a u s i x = F b by
    simpa only [latticeWordAxis,ite_eq_right hi] using hx.symm)⟩

end OddLogChowla

end

section

namespace OddLogChowla

open Set Topology
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

omit [IsTopologicalGroup G] [T2Space G] in
/-- Compact representatives yield a compact coset space even when the
stabilizer is neither normal nor discrete. -/
theorem compact_quotient_of_representatives (Λ : Subgroup G) (K : Set G) (hK : IsCompact K)
    (hcover : ∀ x : G, ∃ k ∈ K, k⁻¹*x ∈ Λ) : CompactSpace (G ⧸ Λ) := by
  apply isCompact_univ_iff.mp
  have hQ : (QuotientGroup.mk : G → G ⧸ Λ) '' K = univ := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k,hk,hl⟩ := hcover x
    exact ⟨k,hk,QuotientGroup.eq.mpr hl⟩
  exact hQ ▸ hK.image QuotientGroup.continuous_mk

/-- Compact representatives in a subgroup, modulo the original discrete
lattice, give closedness of the subgroup and its lattice saturation,
and compactness of its genuine coset space. Normality is unnecessary. -/
theorem closed_and_cocompact_of_lattice_representatives (Λ H : Subgroup G) [DiscreteTopology Λ]
    (K : Set H) (hK : IsCompact K) (hcover : ∀ x : H, ∃ k ∈ K, (k.val⁻¹*x.val) ∈ Λ) :
    IsClosed (H : Set G) ∧ IsClosed ((H : Set G)*(Λ : Set G)) ∧ CompactSpace (H ⧸ Λ.subgroupOf H) := by
  let B := Subtype.val '' K
  have hB : IsCompact B := hK.image continuous_subtype_val
  have hL : IsClosed (Λ : Set G) := Λ.isClosed_of_discreteTopology
  have hI : IsClosed ((H ⊓ Λ : Subgroup G) : Set G) := by
    have he : ((H ⊓ Λ : Subgroup G) : Set G) = (Subtype.val : Λ → G) '' {g : Λ | g.val ∈ H} := by
      ext x
      exact ⟨fun hx => ⟨⟨x,hx.2⟩,hx.1,rfl⟩,fun ⟨g,hg,he⟩ => he ▸ ⟨hg,g.property⟩⟩
    rw [he]
    exact hL.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete _)
  have hH : (H : Set G) = B*((H ⊓ Λ : Subgroup G) : Set G) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk,hl⟩ := hcover ⟨x,hx⟩
      exact ⟨k.val,⟨k,hk,rfl⟩,k.val⁻¹*x,⟨H.mul_mem (H.inv_mem k.property) hx,hl⟩,mul_inv_cancel_left _ _⟩
    · rintro ⟨_,⟨k,_,rfl⟩,l,hl,rfl⟩
      exact H.mul_mem k.property hl.1
  have hs : (H : Set G)*(Λ : Set G) = B*(Λ : Set G) := by
    apply le_antisymm
    · rintro _ ⟨x,hx,l,hl,rfl⟩
      obtain ⟨k,hk,hx'⟩ := hcover ⟨x,hx⟩
      exact ⟨k.val,⟨k,hk,rfl⟩,k.val⁻¹*x*l,Λ.mul_mem hx' hl,by simp only [←mul_assoc,mul_inv_cancel,one_mul]⟩
    · apply Set.mul_subset_mul_right
      rintro _ ⟨k,_,rfl⟩
      exact k.property
  exact ⟨hH ▸ hI.mul_left_of_isCompact hB,hs ▸ hL.mul_left_of_isCompact hB,
    compact_quotient_of_representatives (Λ.subgroupOf H) K hK hcover⟩

end OddLogChowla

end
