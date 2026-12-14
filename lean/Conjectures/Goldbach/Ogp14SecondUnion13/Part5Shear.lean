import Mathlib

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Finset Matrix
open scoped Classical
noncomputable section
namespace SecondUnion.Geometry.Shear

abbrev M (q : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod q)
abbrev L (q : ℕ) := Matrix.GeneralLinearGroup (Fin 2) (ZMod q)
abbrev V (q : ℕ) := Fin 2 → ZMod q

variable {q : ℕ} [Fact q.Prime]
def D (x y : V q) := x 0 * y 1 - x 1 * y 0

lemma eq_smul {x y : V q} (hx : x ≠ 0) (hd : D x y = 0) :
    ∃ a : ZMod q, y = a • x := by
  unfold D at hd
  by_cases h : x 0 = 0
  · have h' : x 1 ≠ 0 := fun h1 => hx (by funext i; fin_cases i <;> simp [h,h1])
    have hy : y 0 = 0 := by
      apply (mul_eq_zero.mp (show x 1 * y 0 = 0 by rw [h] at hd; linear_combination -hd)).resolve_left h'
    refine ⟨y 1 / x 1, ?_⟩
    funext i
    fin_cases i <;> simp [h,hy,h']
  refine ⟨y 0 / x 0, ?_⟩
  funext i
  fin_cases i <;> simp [h]
  field_simp
  linear_combination hd

lemma decompose {x y : V q} (h : D x y ≠ 0) (z : V q) :
    ∃ a b : ZMod q, z = a • x + b • y := by
  refine ⟨D z y / D x y, D x z / D x y, ?_⟩
  funext i
  fin_cases i <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
    field_simp <;> unfold D <;> ring!

lemma eq_one {x y : V q} {g : L q} (h : D x y ≠ 0)
    (hx : g.val *ᵥ x = x) (hy : g.val *ᵥ y = y) : g = 1 := by
  have eh (z : V q) : g.val *ᵥ z = z := by
    obtain ⟨a,b,rfl⟩ := decompose h z
    rw [mulVec_add, mulVec_smul, mulVec_smul, hx,hy]
  apply Units.ext
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  simpa using eh z

lemma det_apply (g : M q) (x y : V q) :
    D (g *ᵥ x) (g *ᵥ y) = g.det * D x y := by
  simp only [D,mulVec,dotProduct,Fin.sum_univ_two,Matrix.det_fin_two]
  ring

lemma nonsplit {x : V q} {g : L q} (hx : x ≠ 0)
    (h : ¬ IsSquare (g.val.trace^2 - 4 * g.val.det)) :
    D x (g.val *ᵥ x) ≠ 0 := by
  intro e
  obtain ⟨a,ha⟩ := eq_smul hx e
  have hd := (Matrix.exists_mulVec_eq_zero_iff (M := g.val - a • (1:M q))).mp
    ⟨x,hx,by rw [Matrix.sub_mulVec, Matrix.smul_mulVec,one_mulVec,ha,sub_self]⟩
  apply h
  refine ⟨g.val.trace - 2*a,?_⟩
  simp [Matrix.trace_fin_two, Matrix.det_fin_two] at hd ⊢
  linear_combination -4*hd

lemma fixed_of_order {g : L q} (h : g^q = 1) :
    ∃ x : V q, x ≠ 0 ∧ g.val *ᵥ x = x := by
  have e : (g.val - 1)^q = 0 := by
    rw [sub_pow_char_of_commute _ (Commute.one_right _), ← Units.val_pow_eq_pow_val, h, one_pow]
    simp
  have hd := congrArg Matrix.det e
  rw [Matrix.det_pow,Matrix.det_zero] at hd
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ((pow_eq_zero_iff (Fact.out : q.Prime).ne_zero).mp hd)
  rw [Matrix.sub_mulVec, one_mulVec,sub_eq_zero] at he
  exact ⟨x,hx,he⟩

lemma shear {g : L q} (hn : g ≠ 1) (ho : g^q = 1)
    {x y : V q} (h : D x y ≠ 0) (hx : g.val *ᵥ x = x) (k : ZMod q) :
    ∃ n : ℕ, (g^n).val *ᵥ x = x ∧ (g^n).val *ᵥ y = y + k • x := by
  have hd : g.val.det = 1 := by
    rw [← ZMod.pow_card g.val.det, ← Matrix.det_pow, ← Units.val_pow_eq_pow_val,ho]
    simp
  have he : D x (g.val *ᵥ y - y) = 0 := by
    have hu := det_apply g.val x y
    rw [hx,hd,one_mul] at hu
    simp only [D,Pi.sub_apply] at hu ⊢
    linear_combination hu
  have nx : x ≠ 0 := fun e => h (by simp [D,e])
  obtain ⟨a,ha⟩ := eq_smul nx he
  have ha' : a ≠ 0 := by
    intro he
    rw [he, zero_smul,sub_eq_zero] at ha
    exact hn (eq_one h hx ha)
  have iter (n : ℕ) :
      (g^n).val *ᵥ x = x ∧ (g^n).val *ᵥ y = y + ((n:ZMod q)*a) • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Units.val_mul, ← mulVec_mulVec,← mulVec_mulVec,ih.1,ih.2,hx,
        mulVec_add,mulVec_smul,hx,sub_eq_iff_eq_add.mp ha,Nat.cast_succ,add_mul,one_mul,add_smul]
      exact ⟨rfl,by abel⟩
  simpa only [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ha'] using
    (show ∃ n : ℕ, (g^n).val *ᵥ x = x ∧
      (g^n).val *ᵥ y = y + ((((k/a).val:ℕ):ZMod q)*a) • x from
      ⟨(k/a).val,iter _⟩)

def transitive (H : Subgroup (L q)) :=
    ∀ x y : V q, x ≠ 0 → y ≠ 0 → ∃ g ∈ H, g.val *ᵥ x = y

lemma move (H : Subgroup (L q)) {g : L q} (hg : g ∈ H) (hn : g ≠ 1) (ho : g^q = 1)
    {x y : V q} (h : D x y ≠ 0) (hx : g.val *ᵥ x = x)
    (a b c : ZMod q) (hb : b ≠ 0) :
    ∃ f ∈ H, f.val *ᵥ (a • x + b • y) = c • x + b • y := by
  obtain ⟨n,he,he'⟩ := shear hn ho h hx ((c-a)/b)
  refine ⟨_,H.pow_mem hg n,?_⟩
  rw [mulVec_add,mulVec_smul,mulVec_smul,he,he',smul_add,smul_smul,mul_div_cancel₀ _ hb,
    sub_smul]
  abel

lemma transitive_of_conj (H : Subgroup (L q)) {g : L q} (hg : g ∈ H) (hn : g ≠ 1) (ho : g^q = 1)
    (b : L q) (hb : ¬ IsSquare (b.val.trace^2 - 4*b.val.det)) (hc : b * g * b⁻¹ ∈ H) :
    transitive H := by
  obtain ⟨x,hx,hg'⟩ := fixed_of_order ho
  let y := b.val *ᵥ x
  let f := b * g * b⁻¹
  have hy : f.val *ᵥ y = y := by
    unfold f y
    rw [mulVec_mulVec, ← Units.val_mul,inv_mul_cancel_right,Units.val_mul,← mulVec_mulVec,hg']
  have hf : f ≠ 1 := by
    intro he
    apply hn
    calc
      g = b⁻¹ * f * b := by unfold f; group
      _ = 1 := by rw [he]; group
  have hfq : f^q = 1 := by rw [show f = _ from rfl,conj_pow,ho]; group
  have h : D x y ≠ 0 := nonsplit hx hb
  have h' : D y x ≠ 0 := by rw [show D y x = -D x y by unfold D; ring]; exact neg_ne_zero.mpr h
  have reach (z : V q) (hz : z ≠ 0) : ∃ a ∈ H, a.val *ᵥ z = x + y := by
    obtain ⟨u,v,rfl⟩ := decompose h z
    by_cases hv : v = 0
    · have hu : u ≠ 0 := fun e => hz (by simp [e,hv])
      obtain ⟨a,ha,ha'⟩ := move H hc hf hfq h' hy v u 1 hu
      obtain ⟨d,hd,hd'⟩ := move H hg hn ho h hg' u 1 1 one_ne_zero
      refine ⟨_,H.mul_mem hd ha,?_⟩
      rw [Units.val_mul,← mulVec_mulVec,add_comm,ha',add_comm,hd',one_smul,one_smul]
    · obtain ⟨a,ha,ha'⟩ := move H hg hn ho h hg' u v 1 hv
      obtain ⟨d,hd,hd'⟩ := move H hc hf hfq h' hy v 1 1 one_ne_zero
      refine ⟨_,H.mul_mem hd ha,?_⟩
      rw [Units.val_mul,← mulVec_mulVec,ha',add_comm,hd',one_smul,one_smul,add_comm]
  intro z w hz hw
  obtain ⟨a,ha,ha'⟩ := reach z hz
  obtain ⟨d,hd,hd'⟩ := reach w hw
  refine ⟨_,H.mul_mem (H.inv_mem hd) ha,?_⟩
  rw [Units.val_mul,← mulVec_mulVec,ha',← hd',mulVec_mulVec,← Units.val_mul, inv_mul_cancel, Units.val_one,one_mulVec]

def big (H : Subgroup (L q)) : Prop :=
  q ∣ Nat.card H ∧ ∃ b ∈ H, ¬ IsSquare (b.val.trace^2 - 4*b.val.det)

lemma isolated {Γ T : Type} [Group Γ] [Group T] [Finite T] (ρ : Γ →* L q)
    (hb : big ρ.range) (σ : Γ →* T) (hcop : ¬ q ∣ Nat.card T) :
    transitive (σ.ker.map ρ) := by
  obtain ⟨hq,b,⟨β,rfl⟩,hb⟩ := hb
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' q hq
  let n := Nat.card T
  obtain ⟨γ,hγ⟩ := g.property
  have he : γ^n ∈ σ.ker := by rw [MonoidHom.mem_ker,map_pow]; exact pow_card_eq_one'
  have hne : (g^n).val ≠ 1 := by
    intro h
    have e : g^n = 1 := Subtype.ext h
    exact hcop (hg ▸ orderOf_dvd_of_pow_eq_one e)
  have ho : ((g^n).val)^q = 1 := by
    have e := pow_orderOf_eq_one g
    rw [hg] at e
    rw [← Subgroup.coe_pow,pow_right_comm,e,one_pow]
    rfl
  have eq : ρ (γ^n) = (g^n).val := by rw [map_pow,hγ];rfl
  refine transitive_of_conj _ ⟨_,he,eq⟩ hne ho _ hb ?_
  refine ⟨β * γ^n * β⁻¹,?_, by rw [map_mul,map_mul,map_inv,eq]⟩
  change σ (β * γ^n * β⁻¹) = 1
  rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp he,mul_one,mul_inv_cancel]

lemma coprime {s : ℕ} [Fact s.Prime] (h : s < q) (hq : 3 < q) : ¬ q ∣ Nat.card (L s) := by
  rw [Matrix.card_GL_field, Fin.prod_univ_two,ZMod.card]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one]
  have ps := (Fact.out : s.Prime)
  have pq := (Fact.out : q.Prime)
  have hs := ps.two_le
  have hn : s+1 < q := by
    have hq' := pq.eq_two_or_odd
    have hs' := ps.eq_two_or_odd
    omega
  rw [show s^2-1 = (s-1)*(s+1) by rw [Nat.sub_mul,mul_add,one_mul,mul_one,sq]; omega,
    show s^2-s = (s-1)*s by rw [Nat.sub_mul,one_mul,sq]]
  simp only [pq.dvd_mul]
  have h1 := Nat.not_dvd_of_pos_of_lt (show 0 < s-1 by omega) (show s-1 < q by omega)
  have h2 := Nat.not_dvd_of_pos_of_lt (show 0 < s+1 by omega) hn
  exact fun h' => by rcases h' with (h'|h')|(h'|h') <;> first | exact h1 h' | exact h2 h' | exact Nat.not_dvd_of_pos_of_lt ps.pos h h'

lemma trans {Γ : Type} [Group Γ] (ρ : Γ →* L q) (hb : big ρ.range) :
    transitive ρ.range := by
  intro x y hx hy
  obtain ⟨g,⟨a,_,he⟩,he'⟩ := isolated ρ hb (1 : Γ →* Unit)
    (by simpa using (Fact.out : q.Prime).not_dvd_one) x y hx hy
  exact ⟨g,⟨a,he⟩,he'⟩

lemma both {Γ : Type} [Group Γ] {s : ℕ} [Fact s.Prime]
    (ρ : Γ →* L s) (σ : Γ →* L q) (ha : big ρ.range) (hb : big σ.range)
    (hsq : s < q) (hq : 3 < q) :
    ∀ x y : V s, ∀ z w : V q, x ≠ 0 → y ≠ 0 → z ≠ 0 → w ≠ 0 →
      ∃ g ∈ (ρ.prod σ).range, g.1.val *ᵥ x = y ∧ g.2.val *ᵥ z = w := by
  intro x y z w hx hy hz hw
  obtain ⟨_,⟨a,rfl⟩,he⟩ := trans ρ ha x y hx hy
  have hz' : (σ a).val *ᵥ z ≠ 0 := by
    intro h
    apply hz
    have e := congrArg (fun v => ((σ a)⁻¹).val *ᵥ v) h
    simpa only [mulVec_mulVec,← Units.val_mul,inv_mul_cancel, Units.val_one,
      one_mulVec,mulVec_zero] using e
  obtain ⟨_,⟨b,hb',rfl⟩,hf⟩ := isolated σ hb ρ (coprime hsq hq) _ w hz' hw
  refine ⟨_,⟨b*a,rfl⟩,?_⟩
  change (ρ (b*a)).val *ᵥ x = y ∧ (σ (b*a)).val *ᵥ z = w
  rw [map_mul,MonoidHom.mem_ker.mp hb',one_mul,map_mul,Units.val_mul,← mulVec_mulVec]
  exact ⟨he,hf⟩

end SecondUnion.Geometry.Shear
end
