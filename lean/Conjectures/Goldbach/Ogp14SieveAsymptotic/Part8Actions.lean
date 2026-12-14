import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part5Interfaces

open OAI.NumberTheory.Transcendence Arith
open FiniteLevel ArtinLines Cutoff IdealCount
open scoped Classical
noncomputable section
namespace Artin

variable {r : ℕ} {l : Nat.Primes}

-- The two permutation actions are on marked quotient lines and on full
-- affine frames. Translation by a column moves at least one coordinate.
structure LocalTerm (L : Layer r l) where
  space : Space
  coeff : ℝ
  factors : ∀ σ, L.trivialAt σ → space.ρ σ = 1
  movement : ∀ x : space.X, ∃ u : Fin (l.val ^ r) → Fin r → V l.val,
    ∀ i j σ τ, L.g σ = AddEquiv.refl _ → L.g τ = AddEquiv.refl _ →
      L.v σ = u i → L.v τ = u j → space.ρ σ x = space.ρ τ x → i = j

def LocalTerm.value {L : Layer r l} (t : LocalTerm L) (σ : GQ) :=
  t.coeff * t.space.fixed σ

def LocalTerm.mass {L : Layer r l} (t : LocalTerm L) :=
  |t.coeff| * t.space.size

namespace Actions

variable {n : ℕ} [Fact n.Prime]

abbrev Aff (r n : ℕ) := (V n ≃+ V n) × (Fin r → V n)

def compose (a b : Aff r n) : Aff r n :=
  (b.1.trans a.1, fun i => a.2 i + a.1 (b.2 i))

def datum (L : Layer r l) (σ : GQ) : Aff r l.val := (L.g σ, L.v σ)

lemma datum_mul (L : Layer r l) (σ τ : GQ) :
    datum L (σ * τ) = compose (datum L σ) (datum L τ) :=
  Prod.ext (AddEquiv.ext (L.lin σ τ)) (funext (L.cocycle σ τ))

def action (L : Layer r l) {X : Type} [Finite X] (f : Aff r l.val → X → X)
    (inj : ∀ a, Function.Injective (f a))
    (mul : ∀ a b x, f (compose a b) x = f a (f b x)) : Space where
  X := X
  ρ := MonoidHom.mk' (fun σ => Equiv.ofBijective (f (datum L σ))
    (Finite.injective_iff_bijective.mp (inj _))) (by
      intro σ τ
      apply Equiv.ext
      intro x
      change f (datum L (σ * τ)) x = f (datum L σ) (f (datum L τ) x)
      rw [datum_mul, mul])
  lc := L.lc.comp fun a => Equiv.ofBijective (f a) (Finite.injective_iff_bijective.mp (inj _))

def e₀ (n : ℕ) : V n := ![1, 0]
def e₁ (n : ℕ) : V n := ![0, 1]

lemma coords {Y : Type} [AddCommGroup Y] [Module (ZMod n) Y] (f : V n →+ Y) (x : V n) :
    f x = x 0 • f (e₀ n) + x 1 • f (e₁ n) := by
  have hx : x = x 0 • e₀ n + x 1 • e₁ n := by
    funext i
    fin_cases i <;> simp [e₀, e₁]
  let F := f.toZModLinearMap n
  exact (congrArg F hx).trans (by rw [map_add, map_smul, map_smul]; rfl)

lemma coord_ext {Y : Type} [AddCommGroup Y] [Module (ZMod n) Y] {f g : V n →+ Y}
    (h : f (e₀ n) = g (e₀ n)) (k : f (e₁ n) = g (e₁ n)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  rw [coords f x, coords g x, h, k]

abbrev Cov (n : ℕ) := {f : V n →+ ZMod n // f ≠ 0}
abbrev Mark (r n : ℕ) := Cov n × (Fin r → ZMod n)

-- The vertical line has equation x₀ = 0. Every other kernel has equation
-- x₁ = a x₀. The unit records the scale of its defining covector.
def form (d : Option (ZMod n)) (u : (ZMod n)ˣ) : V n →+ ZMod n where
  toFun x := u.val * (match d with
    | none => x 0
    | some a => x 1 - a * x 0)
  map_zero' := by cases d <;> simp
  map_add' := by
    intro x y
    cases d <;> simp <;> ring

lemma form0 (d : Option (ZMod n)) (u : (ZMod n)ˣ) :
    form d u (e₀ n) = u.val * (match d with | none => 1 | some a => -a) := by
  cases d <;> simp [form,e₀]

lemma form1 (d : Option (ZMod n)) (u : (ZMod n)ˣ) :
    form d u (e₁ n) = if d = none then 0 else u.val := by
  cases d <;> simp [form,e₁]

def marked (z : Option (ZMod n) × (ZMod n)ˣ) : Cov n :=
  ⟨form z.1 z.2, by
    rintro h
    obtain ⟨d,u⟩ := z
    cases d
    · have := DFunLike.congr_fun h (e₀ n)
      simp [form0] at this
    · have := DFunLike.congr_fun h (e₁ n)
      simp [form1] at this⟩

lemma marked_bij : Function.Bijective (marked (n := n)) := by
  constructor
  · rintro ⟨d,u⟩ ⟨e,v⟩ h
    have h0 : form d u (e₀ n) = form e v (e₀ n) :=
      DFunLike.congr_fun (congrArg Subtype.val h) _
    have h1 : form d u (e₁ n) = form e v (e₁ n) :=
      DFunLike.congr_fun (congrArg Subtype.val h) _
    cases d <;> cases e <;> simp [form0,form1] at h0 h1 ⊢
    · exact Units.ext h0
    · exact (v.ne_zero h1.symm).elim
    · have he := Units.ext h1
      subst v
      exact ⟨mul_left_cancel₀ u.ne_zero h0, rfl⟩
  · rintro ⟨f,hf⟩
    by_cases h : f (e₁ n) = 0
    · have h' : f (e₀ n) ≠ 0 := fun h0 => hf (coord_ext h0 h)
      refine ⟨(none,Units.mk0 _ h'),Subtype.ext ?_⟩
      apply coord_ext <;> simp [marked,form0,form1,h]
    · refine ⟨(some (-(f (e₀ n) / f (e₁ n))),Units.mk0 _ h),Subtype.ext ?_⟩
      apply coord_ext <;> simp [marked,form0,form1]
      rw [mul_comm, div_mul_cancel₀ _ h]

def classify (n : ℕ) [Fact n.Prime] : Option (ZMod n) × (ZMod n)ˣ ≃ Cov n :=
  Equiv.ofBijective marked marked_bij

lemma onto_cov (f : Cov n) : Function.Surjective f.val := by
  obtain ⟨⟨d,u⟩,rfl⟩ := marked_bij.surjective f
  intro a
  let F := (form d u).toZModLinearMap n
  have h : ∃ x, F x = u.val := by
    cases d
    · exact ⟨e₀ n, by change form none u _ = _; simp [form0]⟩
    · exact ⟨e₁ n, by change form (some _) u _ = _; simp [form1]⟩
  obtain ⟨x,hx⟩ := h
  refine ⟨(a / u.val) • x, ?_⟩
  change F _ = a
  rw [map_smul, hx, smul_eq_mul, div_mul_cancel₀ _ u.ne_zero]

def turn (a : Aff r n) (z : Mark r n) : Mark r n :=
  (⟨z.1.val.comp a.1.symm.toAddMonoidHom, by
    intro h
    apply z.1.property
    apply AddMonoidHom.ext
    intro x
    simpa using DFunLike.congr_fun h (a.1 x)⟩,
   fun i => z.2 i + z.1.val (a.1.symm (a.2 i)))

lemma turn_inj (a : Aff r n) : Function.Injective (turn a) := by
  rintro ⟨f,b⟩ ⟨h,c⟩ e
  have he : f = h := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro y
    simpa [turn] using congrArg (fun x : Mark r n => x.1.val (a.1 y)) e
  subst h
  refine Prod.ext rfl (funext fun i => ?_)
  simpa [turn] using congrArg (fun x : Mark r n => x.2 i) e

lemma turn_mul (a b : Aff r n) (x : Mark r n) :
    turn (compose a b) x = turn a (turn b x) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp [turn,compose,add_comm,add_left_comm]

def test (a : Aff r n) (d : Option (ZMod n)) : Prop :=
  match d with
  | none => ∀ w ∈ cols r n a.1 a.2, w.1 = 0
  | some t => ∀ w ∈ cols r n a.1 a.2, w.2 = t * w.1

lemma turn_fix (a : Aff r n) (f : Cov n) (b : Fin r → ZMod n) :
    turn a (f,b) = (f,b) ↔
      (∀ x, f.val (a.1 x - x) = 0) ∧ (∀ i, f.val (a.2 i) = 0) := by
  simp only [turn, Prod.mk.injEq, Subtype.ext_iff, AddMonoidHom.ext_iff,
    AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, funext_iff, add_eq_left,
    map_sub, sub_eq_zero]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨fun x => by simpa using (h (a.1 x)).symm, fun i => (h _).symm.trans (k i)⟩
  · rintro ⟨h,k⟩
    have he (x) : f.val (a.1.symm x) = f.val x := by simpa using (h (a.1.symm x)).symm
    exact ⟨he,fun i => (he _).trans (k i)⟩

lemma test_iff (a : Aff r n) (d : Option (ZMod n)) (u : (ZMod n)ˣ)
    (b : Fin r → ZMod n) :
    turn a (classify n (d,u),b) = (classify n (d,u),b) ↔ test a d := by
  rw [turn_fix]
  change ((∀ x, form d u (a.1 x - x) = 0) ∧ (∀ i, form d u (a.2 i) = 0)) ↔ _
  cases d with
  | none =>
    rw [test, cols_all _ _ _ _ (fun w => w.1 = 0)]
    simp [form,pair]
  | some t =>
    rw [test, cols_all _ _ _ _ (fun w => w.2 = t * w.1)]
    simp [form,pair,sub_eq_zero]

lemma test_card (a : Aff r n) :
    Nat.card {d // test a d} = lines r n a.1 a.2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Nat.cast_id
    (Finset.filter (test a) Finset.univ).card, ← Finset.sum_boole, Fintype.sum_option]
  simp [test,lines,Finset.sum_boole,add_comm]

def frameEquiv (r n : ℕ) [Fact n.Prime] :
    Option (ZMod n) × ((ZMod n)ˣ × (Fin r → ZMod n)) ≃ Mark r n :=
  (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (classify n) (Equiv.refl _))

-- Each fixed kernel contributes all unit scales and all r offsets.
def mult (r n : ℕ) := Nat.card ((ZMod n)ˣ × (Fin r → ZMod n))

lemma turn_card (a : Aff r n) :
    Nat.card {z // turn a z = z} = lines r n a.1 a.2 * mult r n := by
  rw [← test_card, mult, ← Nat.card_prod]
  apply Nat.card_congr
  symm
  let E := frameEquiv r n
  refine Equiv.ofBijective
    (fun z => ⟨E (z.1.val,z.2), (test_iff a _ _ _).mpr z.1.property⟩) ⟨?_,?_⟩
  · intro z w h
    have he := E.injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Prod.mk.inj he).2
  · rintro ⟨z,hz⟩
    obtain ⟨⟨d,u,b⟩,rfl⟩ := E.surjective z
    exact ⟨(⟨d,(test_iff a d u b).mp hz⟩,u,b), rfl⟩

def codes (r n : ℕ) [Fact n.Prime] : Fin (n ^ r) ≃ (Fin r → ZMod n) :=
  (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm

def lineTerm (L : Layer r l) [Fact l.val.Prime] : LocalTerm L := by
  letI : Finite (Mark r l.val) := Finite.of_injective _ (frameEquiv r l.val).symm.injective
  refine ⟨action L turn turn_inj turn_mul, (mult r l.val : ℝ)⁻¹, ?_, ?_⟩
  · intro σ h
    apply Equiv.ext
    intro z
    change turn (L.g σ, L.v σ) z = z
    rw [h.1, h.2]
    exact Prod.ext rfl (funext fun i => by simp [turn])
  · intro z
    change Mark r l.val at z
    choose s hs using onto_cov z.1
    refine ⟨fun i k => s (codes r l.val i k), ?_⟩
    intro i j σ τ hg hk hv hw he
    change turn (L.g σ, L.v σ) z = turn (L.g τ, L.v τ) z at he
    rw [hg,hk,hv,hw] at he
    apply (codes r l.val).injective
    funext k
    simpa [turn,hs] using congrArg (fun t : Mark r l.val => t.2 k) he

lemma line_mass (L : Layer r l) [Fact l.val.Prime] :
    (lineTerm L).mass = l.val + (1 : ℝ) := by
  have hp : (0 : ℝ) < mult r l.val := by exact_mod_cast (Nat.card_pos (α :=
    (ZMod l.val)ˣ × (Fin r → ZMod l.val)))
  change |(mult r l.val : ℝ)⁻¹| * (Nat.card (Mark r l.val) : ℝ) = _
  rw [abs_of_pos (inv_pos.mpr hp), ← Nat.card_congr (frameEquiv r l.val),
    Nat.card_prod, Nat.card_eq_fintype_card (α := Option (ZMod l.val)),
    Fintype.card_option,ZMod.card, Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  change _ * (_ * (mult r l.val : ℝ)) = _
  field_simp

lemma line_value (L : Layer r l) [Fact l.val.Prime] (σ : GQ) :
    (lineTerm L).value σ = (lines r l.val (L.g σ) (L.v σ) : ℝ) := by
  have hp : (0 : ℝ) < mult r l.val := by exact_mod_cast (Nat.card_pos (α :=
    (ZMod l.val)ˣ × (Fin r → ZMod l.val)))
  change (mult r l.val : ℝ)⁻¹ * (Nat.card {z // turn (datum L σ) z = z} : ℝ) = _
  rw [turn_card, Nat.cast_mul]
  change _ * ((lines r l.val (L.g σ) (L.v σ) : ℝ) * _) = _
  field_simp

lemma compose_inj (a : Aff r n) : Function.Injective (compose a) := by
  intro b c he
  apply Prod.ext
  · apply AddEquiv.ext
    intro x
    exact a.1.injective (congrArg (fun z : Aff r n => z.1 x) he)
  · funext i
    exact a.1.injective (add_left_cancel (a := a.2 i)
      (congrArg (fun z : Aff r n => z.2 i) he))

lemma compose_mul (a b z : Aff r n) : compose (compose a b) z = compose a (compose b z) := by
  exact Prod.ext rfl (funext fun i => by simp [compose,add_assoc])

-- Left multiplication on affine frames is free, so only the identity
-- contributes to the correction term.
def regTerm (L : Layer r l) [Fact l.val.Prime] : LocalTerm L := by
  refine ⟨action L compose compose_inj compose_mul,
    -((l.val : ℝ) / Nat.card (Aff r l.val)), ?_, ?_⟩
  · intro σ h
    apply Equiv.ext
    intro z
    change compose (L.g σ, L.v σ) z = z
    rw [h.1,h.2]
    exact Prod.ext rfl (funext fun i => by simp [compose])
  · intro z
    change Aff r l.val at z
    refine ⟨fun i k _ => codes r l.val i k, ?_⟩
    intro i j σ τ hg hk hv hw he
    change compose (L.g σ, L.v σ) z = compose (L.g τ, L.v τ) z at he
    rw [hg,hk,hv,hw] at he
    apply (codes r l.val).injective
    funext k
    simpa [compose] using congrArg (fun t : Aff r l.val => t.2 k 0) he

lemma compose_fixed (L : Layer r l) (σ : GQ) (z : Aff r l.val)
    (h : compose (datum L σ) z = z) : L.trivialAt σ := by
  have hg : L.g σ = AddEquiv.refl _ := by
    apply AddEquiv.ext
    intro x
    obtain ⟨y,rfl⟩ := z.1.surjective x
    exact congrArg (fun t : Aff r l.val => t.1 y) h
  refine ⟨hg,funext fun i => ?_⟩
  simpa [compose,datum,hg] using congrArg (fun t : Aff r l.val => t.2 i) h

lemma reg_mass (L : Layer r l) [Fact l.val.Prime] :
    (regTerm L).mass = (l.val : ℝ) := by
  have h : 0 < Nat.card (Aff r l.val) := Nat.card_pos
  change |(-((l.val : ℝ) / Nat.card (Aff r l.val)))| * Nat.card (Aff r l.val) = _
  rw [abs_neg, abs_of_nonneg (by positivity), div_mul_cancel₀ _ (by positivity)]

lemma reg_value (L : Layer r l) [Fact l.val.Prime] (σ : GQ) :
    (regTerm L).value σ = -(if L.trivialAt σ then (l.val : ℝ) else 0) := by
  change -((l.val : ℝ) / Nat.card (Aff r l.val)) *
    (Nat.card {z // compose (datum L σ) z = z} : ℝ) = _
  split_ifs with h
  · have hp : 0 < Nat.card (Aff r l.val) := Nat.card_pos
    have e : {z // compose (datum L σ) z = z} ≃ Aff r l.val :=
      Equiv.subtypeUnivEquiv fun z => by
        unfold datum
        rw [h.1,h.2]
        exact Prod.ext rfl (funext fun i => by simp [compose])
    rw [Nat.card_congr e, neg_mul, div_mul_cancel₀ _ (by positivity)]
  · have : IsEmpty {z // compose (datum L σ) z = z} :=
      ⟨fun z => h (compose_fixed L σ z.val z.property)⟩
    simp

end Actions

open Actions

theorem quotient_lines (L : Layer r l) [Fact l.val.Prime] :
    ∃ t : LocalTerm L, t.mass = l.val + (1 : ℝ) ∧
      ∀ σ, t.value σ = (lines r l.val (L.g σ) (L.v σ) : ℝ) := by
  exact ⟨lineTerm L, line_mass L, line_value L⟩

theorem affine_frames (L : Layer r l) :
    ∃ t : LocalTerm L, t.mass = l.val ∧
      ∀ σ, t.value σ = -(if L.trivialAt σ then (l.val : ℝ) else 0) := by
  let : Fact l.val.Prime := ⟨l.property⟩
  exact ⟨regTerm L, reg_mass L, reg_value L⟩

def TwoTerms (L : Layer r l) :=
  ∃ a b : LocalTerm L, a.mass + b.mass = 2*(l.val : ℝ)+1 ∧
    ∀ σ, a.value σ + b.value σ = if L.fails σ then 1 else 0

theorem two_terms (L : Layer r l) : TwoTerms L := by
  let : Fact l.val.Prime := ⟨l.property⟩
  obtain ⟨a,ha,ea⟩ := quotient_lines L
  obtain ⟨b,hb,eb⟩ := affine_frames L
  refine ⟨a,b,by rw [ha,hb]; ring,fun σ => ?_⟩
  rw [ea,eb,line_count]
  simp only [Layer.fails, Layer.trivialAt, Nat.cast_add, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  split_ifs <;> simp_all
  all_goals apply ite_eq_right; tauto

-- Tensor over the primes of the squarefree modulus.
namespace Actions

variable {ι : Type} [Fintype ι]

def tensor (S : ι → Space) : Space where
  X := ∀ i, (S i).X
  ρ := MonoidHom.mk' (fun σ => Equiv.piCongrRight (fun i => (S i).ρ σ)) (by
    intro σ τ
    apply Equiv.ext
    intro x
    funext i
    change (S i).ρ (σ * τ) (x i) = (S i).ρ σ ((S i).ρ τ (x i))
    rw [map_mul,Equiv.Perm.mul_apply])
  lc := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    have h : ∀ᶠ τ in nhds σ, ∀ i, (S i).ρ τ = (S i).ρ σ :=
      Filter.eventually_all.mpr fun i => (IsLocallyConstant.iff_eventually_eq _).mp (S i).lc σ
    exact h.mono fun τ hτ => congrArg Equiv.piCongrRight (funext hτ)

lemma tensor_fixed (S : ι → Space) (σ : GQ) :
    (tensor S).fixed σ = ∏ i, (S i).fixed σ := by
  have e : {x : (tensor S).X // (tensor S).ρ σ x = x} ≃
      (∀ i, {y : (S i).X // (S i).ρ σ y = y}) :=
    (Equiv.subtypeEquivRight fun _ => funext_iff).trans
      (Equiv.subtypePiEquivPi (β := fun i => (S i).X) (p := fun i y => (S i).ρ σ y = y))
  unfold Space.fixed
  rw [Nat.card_congr e,Nat.card_pi,Nat.cast_prod]

lemma tensor_size (S : ι → Space) :
    (tensor S).size = ∏ i, (S i).size := by
  change (Nat.card (∀ i, (S i).X) : ℝ) = _
  rw [Nat.card_pi,Nat.cast_prod]
  rfl

lemma aff_bound (r : ℕ) (l : Nat.Primes) :
    Nat.card (Aff r l.val) ≤ l.val ^ (2*r+4) := by
  let : Fact l.val.Prime := ⟨l.property⟩
  have h : Nat.card (V l.val ≃+ V l.val) ≤ Nat.card (V l.val × V l.val) := by
    apply Nat.card_le_card_of_injective (fun g => (g (e₀ l.val), g (e₁ l.val)))
    intro a b hab
    have he : a.toAddMonoidHom = b.toAddMonoidHom :=
      coord_ext (Prod.mk.inj hab).1 (Prod.mk.inj hab).2
    have ha := DFunLike.congr_fun he
    exact AddEquiv.ext ha
  rw [Aff,Nat.card_prod]
  refine (Nat.mul_le_mul_right _ h).trans_eq ?_
  rw [Nat.card_prod, Nat.card_fun (α := Fin r) (β := V l.val), Nat.card_fin]
  have hv : Nat.card (V l.val) = l.val ^ 2 := by
    rw [V,Nat.card_fun,Nat.card_zmod,Nat.card_fin]
  rw [hv, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  omega

lemma factors_eq {L : Layer r l} (t : LocalTerm L) {σ τ : GQ}
    (h : datum L σ = datum L τ) : t.space.ρ σ = t.space.ρ τ := by
  have e : datum L (σ⁻¹ * τ) = datum L 1 := by
    rw [datum_mul, ← h, ← datum_mul, inv_mul_cancel]
  have h1 : L.trivialAt 1 := compose_fixed L 1 (datum L 1) (by rw [← datum_mul, one_mul])
  have h2 := t.factors (σ⁻¹ * τ)
    ⟨(congrArg Prod.fst e).trans h1.1,(congrArg Prod.snd e).trans h1.2⟩
  rw [map_mul,map_inv,inv_mul_eq_one] at h2
  exact h2

variable {W : WeierstrassCurve ℤ} {P : Fin r → (Curve W).Point} {D : Family P}
  {A : Finset ℕ} {B : Finset ℕ}

def pr (pa : primes A) (i : A) : Nat.Primes := ⟨i.val,pa _ i.property⟩

abbrev Terms (D : Family P) (pa : primes A) := ∀ i : A, LocalTerm (D (pr pa i)).toLayer

def joint {pa : primes A} (t : Terms D pa) : Space := tensor fun i => (t i).space

-- Choose a Galois representative for each permutation in the joint image.
-- Equal affine data force equal permutations in every coordinate.
lemma degree {pa : primes A} (t : Terms D pa) :
    Nat.card (joint t).ρ.range ≤ modN A ^ (2*r+4) := by
  choose s hs using (joint t).ρ.rangeRestrict_surjective
  let f : (joint t).ρ.range → ∀ i : A, Aff r (pr pa i).val :=
    fun x i => datum (D (pr pa i)).toLayer (s x)
  have hf : Function.Injective f := by
    intro x y e
    rw [← hs x, ← hs y]
    apply Subtype.ext
    apply Equiv.ext
    intro z
    funext i
    exact DFunLike.congr_fun (factors_eq (t i) (congrFun e i)) (z i)
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ i : A, i.val ^ (2*r+4) := Finset.prod_le_prod fun i _ => aff_bound r (pr pa i)
    _ = _ := by rw [Finset.prod_pow, Finset.prod_coe_sort A (fun i => i)]; rfl

lemma outside (pa : primes A) {p : Nat.Primes} (hp : p.val ∉ B ∪ A) (i : A) :
    p ≠ pr pa i := by
  rintro rfl
  exact hp (Finset.mem_union_right _ i.property)

lemma inertia_joint {pa : primes A} (t : Terms D pa) (hc : Compatible P D B)
    (p : Nat.Primes) (hp : p.val ∉ B ∪ A) :
    UnramifiedAt p (fun σ => (joint t).ρ σ = 1) := by
  intro ι s hs
  apply Equiv.ext
  intro z
  funext i
  have h := ((hc p (fun h => hp (Finset.mem_union_left _ h))).2
    (pr pa i) (outside pa hp i)).1 ι s hs
  exact DFunLike.congr_fun ((t i).factors _ h) (z i)

lemma binary (L : Layer r l) (h : TwoTerms L) :
    ∃ f : Bool → LocalTerm L, (∑ b, (f b).mass) = 2*(l.val : ℝ)+1 ∧
      ∀ σ, (∑ b, (f b).value σ) = if L.fails σ then 1 else 0 := by
  obtain ⟨a,b,hm,hv⟩ := h
  exact ⟨fun i => if i then a else b,by simpa [Fintype.sum_bool] using hm,
    fun σ => by simpa [Fintype.sum_bool] using hv σ⟩

variable {pa : primes A}

def weight (t : Terms D pa) : ℝ := ∏ i, (t i).coeff

lemma trace_product (t : Terms D pa) (σ : GQ) :
    weight t * (joint t).fixed σ = ∏ i, (t i).value σ := by
  rw [weight, joint, tensor_fixed, ← Finset.prod_mul_distrib]
  rfl

lemma mass_product (t : Terms D pa) :
    |weight t| * (joint t).size = ∏ i, (t i).mass := by
  rw [weight, Finset.abs_prod, joint, tensor_size, ← Finset.prod_mul_distrib]
  rfl

lemma bit_product (hc : Compatible P D B) (pa : primes A)
    (p : Nat.Primes) (hp : p.val ∉ B ∪ A) :
    bit (event P A ∅) p.val = ∏ i : A,
      if (D (pr pa i)).toLayer.fails (Prime.PIT.Cyclic.F p) then (1 : ℝ) else 0 := by
  have h := hc p (fun h => hp (Finset.mem_union_left _ h))
  rw [Finset.prod_boole]
  have he : (p.val.Prime ∧ event P A ∅ p.val) ↔ ∀ i : A, i ∈ Finset.univ →
      (D (pr pa i)).toLayer.fails (Prime.PIT.Cyclic.F p) := by
    constructor
    · intro e i _
      exact (h.2 _ (outside pa hp i)).2.mp (e.2.2.1 _ i.property)
    · intro e
      exact ⟨p.property,h.1,fun i hi => (h.2 _ (outside pa hp ⟨i,hi⟩)).2.mpr
        (e _ (Finset.mem_univ _)),by simp⟩
  unfold bit
  by_cases hbit : p.val.Prime ∧ event P A ∅ p.val
  · rw [ite_eq_left hbit, ite_eq_left (he.mp hbit)]
  · rw [ite_eq_right hbit, ite_eq_right (mt he.mpr hbit)]

end Actions

theorem expand {W : WeierstrassCurve ℤ} {P : Fin r → (Curve W).Point}
    (D : Family P) {B : Finset ℕ} (hc : Compatible P D B)
    (localTerms : ∀ l : Nat.Primes, TwoTerms (D l).toLayer)
    (A : Finset ℕ) (pa : primes A) :
    Nonempty (Expansion (event P A ∅) r B A) := by
  choose f hf using fun i : A => binary _ (localTerms (pr pa i))
  let t : (A → Bool) → Terms D pa := fun j i => f i (j i)
  let e := (Fintype.equivFin (A → Bool)).symm
  refine ⟨⟨_,fun k => joint (t (e k)),fun k => weight (t (e k)),?_,?_,
    fun k => degree _,fun k => inertia_joint _ hc⟩⟩
  · intro p hp
    let σ := Prime.PIT.Cyclic.F p
    calc
      _ = ∏ i : A, ∑ b, (f i b).value σ := by
        rw [bit_product hc pa p hp]
        exact Finset.prod_congr rfl fun i _ => ((hf i).2 σ).symm
      _ = ∑ j : A → Bool, ∏ i, (f i (j i)).value σ :=
        Fintype.prod_sum (fun i b => (f i b).value σ)
      _ = _ := (Fintype.sum_equiv e _ _ fun k => trace_product (t (e k)) σ).symm
  · apply le_of_eq
    calc
      _ = ∑ j : A → Bool, ∏ i, (f i (j i)).mass :=
        Fintype.sum_equiv e _ _ fun k => mass_product (t (e k))
      _ = ∏ i : A, ∑ b, (f i b).mass := (Fintype.prod_sum (fun i b => (f i b).mass)).symm
      _ = ∏ i : A, (2*(i.val : ℝ)+1) := Finset.prod_congr rfl fun i _ => (hf i).1
      _ = budget A := Finset.prod_coe_sort A (fun p => 2*(p : ℝ)+1)

end Artin
