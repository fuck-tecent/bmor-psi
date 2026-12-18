import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer015
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer025
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src241

noncomputable section
namespace Singmaster.Transport
open OAI.NumberTheory.ABC.Transport

variable {ι κ α τ : Type}

def SameLaw (x : ι → α) (y : κ → α) : Prop :=
  ∀ a, Nat.card {i // x i = a} * Nat.card κ = Nat.card {j // y j = a} * Nat.card ι

theorem fiber_card [Fintype ι] [Fintype κ] {f : ι → κ} (hf : EvenFibers f)
    (p : κ → Prop) :
    Nat.card {i // p (f i)} = Nat.card {j // p j} * (Fintype.card ι / Fintype.card κ) := by
  obtain ⟨e,he⟩ := hf.exists_prod
  let e' := e.subtypeEquiv (p:=fun i => p (f i)) (q:=fun j => p j.1)
    (by intro j; simp only [he])
  rw [Nat.card_congr (e'.trans (Equiv.prodSubtypeFstEquivSubtypeProd (p:=p))),
    Nat.card_prod,Nat.card_fin]

theorem card_exists_le [Fintype ι] [Finite κ] (p : ι → κ → Prop) :
    Nat.card {j // ∃ i, p i j} ≤ ∑ i, Nat.card {j // p i j} := by
  let f : (Σ i, {j // p i j}) → {j // ∃ i, p i j} :=
    fun x => ⟨x.2.val, x.1, x.2.property⟩
  rw [← Nat.card_sigma]
  apply Nat.card_le_card_of_surjective f
  rintro ⟨j,i,hi⟩
  exact ⟨⟨i,j,hi⟩,rfl⟩

theorem card_aligned [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    [Fintype τ] {x : ι → α} {y : κ → α} (h : SameLaw x y)
    {f : τ → ι} {g : τ → κ} (hf : EvenFibers f) (hg : EvenFibers g) (a : α) :
    Nat.card {t // x (f t) = a} = Nat.card {t // y (g t) = a} := by
  rw [fiber_card hf (fun i => x i = a),fiber_card hg (fun j => y j = a)]
  let A := Fintype.card ι
  let B := Fintype.card κ
  let T := Fintype.card τ
  let I := Nat.card {i // x i = a}
  let J := Nat.card {j // y j = a}
  have hs : I * B = J * A := by simpa [A,B,I,J,Nat.card_eq_fintype_card] using h a
  have h₁ : (T/A)*A = T := Nat.div_mul_cancel hf.dvd
  have h₂ : (T/B)*B = T := Nat.div_mul_cancel hg.dvd
  have hAB : 0 < A*B := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  apply Nat.eq_of_mul_eq_mul_left hAB
  change A*B*(I*(T/A)) = A*B*(J*(T/B))
  calc
    _ = I * B * ((T / A) * A) := by ac_rfl
    _ = J * A * ((T / B) * B) := by rw [hs,h₁,h₂]
    _ = _ := by ac_rfl

theorem SameLaw.perm [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    [Fintype τ] {x : ι → α} {y : κ → α} (h : SameLaw x y)
    {f : τ → ι} {g : τ → κ} (hf : EvenFibers f) (hg : EvenFibers g) :
    ∃ e : Equiv.Perm τ, ∀ t, x (f t) = y (g (e t)) := by
  classical
  let E (a : α) : {t // x (f t) = a} ≃ {t // y (g t) = a} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using card_aligned h hf hg a)
  let e := (Equiv.sigmaFiberEquiv (x ∘ f)).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv (y ∘ g)))
  exact ⟨e,fun t => (E _ ⟨t,rfl⟩).property.symm⟩

theorem SameLaw.repeated [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    [Fintype τ] {x : ι → α} {y : κ → α} (h : SameLaw x y)
    (hι : Fintype.card ι ∣ Fintype.card τ) (hκ : Fintype.card κ ∣ Fintype.card τ) :
    ∃ (f : τ → ι) (g : τ → κ), EvenFibers f ∧ EvenFibers g ∧ ∀ t, x (f t) = y (g t) := by
  obtain ⟨f,hf⟩ := EvenFibers.exists_of_dvd hι
  obtain ⟨g,hg⟩ := EvenFibers.exists_of_dvd hκ
  obtain ⟨e,he⟩ := h.perm hf hg
  exact ⟨f,g ∘ e,hf,hg.comp (EvenFibers.equiv _),he⟩

theorem SameLaw.of_even [Fintype ι] [Fintype κ] [Fintype α]
    {x : ι → α} {y : κ → α} (hx : EvenFibers x) (hy : EvenFibers y) :
    SameLaw x y := by
  intro a
  rw [Nat.card_eq_fintype_card (α:=κ),Nat.card_eq_fintype_card (α:=ι),
    ← hy.card_mul a, ← hx.card_mul a]
  ac_rfl

theorem uniform_layers {D : ι → Type} [Fintype ι] [∀ i, Fintype (D i)]
    [∀ i, Nonempty (D i)] :
    let n := ∏ i, Fintype.card (D i)
    0 < n ∧ ∃ f : ∀ i, Fin n → D i, ∀ i, EvenFibers (f i) := by
  dsimp only
  refine ⟨Finset.prod_pos (fun _ _ => Fintype.card_pos),?_⟩
  have h (i : ι) : ∃ f : Fin (∏ i, Fintype.card (D i)) → D i, EvenFibers f := by
    apply EvenFibers.exists_of_dvd
    rw [Fintype.card_fin]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose f hf using h
  exact ⟨f,hf⟩

theorem fin_boundary (n m : ℕ) :
    Nat.card {j : Fin n // j.val < m ∨ n ≤ j.val+m} ≤ 2*m := by
  let f : {j : Fin n // j.val < m ∨ n ≤ j.val+m} → Bool × Fin m :=
    fun j => if h : j.val.val < m then (true,⟨j.val.val,h⟩)
      else (false,⟨n-1-j.val.val,by have := j.property; have := j.val.isLt; omega⟩)
  have hf : Function.Injective f := by
    rintro ⟨j,hj⟩ ⟨k,hk⟩ he
    apply Subtype.ext; apply Fin.ext
    change j.val = k.val
    simp only [f] at he
    split_ifs at he <;> simp [Fin.ext_iff] at he <;> omega
  simpa [Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective f hf

theorem even_pull [Fintype ι] [Fintype κ] {f : ι → κ} (hf : EvenFibers f)
    {p : κ → Prop} {a b : ℕ} (h : a * Nat.card {j // p j} ≤ b * Fintype.card κ) :
    a * Nat.card {i // p (f i)} ≤ b * Fintype.card ι := by
  rw [fiber_card hf,← mul_assoc]
  apply (Nat.mul_le_mul_right _ h).trans
  rw [mul_assoc,Nat.mul_div_cancel' hf.dvd]

end Singmaster.Transport
end

end Src241

section Src242

noncomputable section
namespace Singmaster.Transport
open Singmaster.Graph OAI.NumberTheory.ABC.Transport

abbrev Cube (σ : Type) (s M : ℕ) := (r : Root σ s) → Fin (M^step r)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s M K C N c₀ : ℕ} [NeZero s]

def mask (x : Cube σ s M) : G σ s ℤ := ofEntry fun r => ((x r).val : ℤ)

omit [DecidableEq σ] in
@[simp] theorem entry_mask (x : Cube σ s M) (r : Root σ s) :
    entry (mask x) r = ((x r).val:ℤ) := by rw [mask,entry_ofEntry]

structure Box (σ : Type) [Fintype σ] [DecidableEq σ] (s M : ℕ) [NeZero s] where
  coord : Cube σ s M
  good : mask coord ∈ lattice σ s

namespace Box

theorem coord_injective : Function.Injective (coord : Box σ s M → _) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ e
  cases e; rfl

instance : Fintype (Box σ s M) := Fintype.ofInjective coord coord_injective

def val (x : Box σ s M) : G σ s ℤ := mask x.coord

theorem mem (x : Box σ s M) : x.val ∈ lattice σ s := x.good

theorem entry_val (x : Box σ s M) (r : Root σ s) : entry x.val r = ((x.coord r).val : ℤ) :=
  entry_mask ..

theorem bounded (x : Box σ s M) : Bounded M x.val := by
  intro r
  rw [entry_val,Int.natAbs_natCast]
  exact (x.coord r).isLt.le

theorem val_injective : Function.Injective (val : Box σ s M → _) := by
  intro x y h
  apply coord_injective
  funext r
  apply Fin.ext
  have he := congrArg (fun g => entry g r) h
  simpa [entry_val] using he

theorem exists_val {g : G σ s ℤ} (hg : g ∈ lattice σ s)
    (h : ∀ r, 0 ≤ entry g r ∧ entry g r < ((M^step r:ℕ):ℤ)) :
    ∃ x : Box σ s M, x.val = g := by
  let X : Cube σ s M := fun r => ⟨(entry g r).toNat,by have := h r; omega⟩
  have he : mask X = g := by
    apply entry_injective
    funext r
    rw [entry_mask]
    exact Int.toNat_of_nonneg (h r).1
  exact ⟨⟨X,by rw [he]; exact hg⟩,he⟩

instance [NeZero M] : Nonempty (Box σ s M) := by
  obtain ⟨x,_⟩ := exists_val (M:=M) ((lattice σ s).one_mem) (by
    intro r
    rw [entry_one]
    exact ⟨le_rfl,by exact_mod_cast pow_pos (NeZero.pos M) (step r)⟩)
  exact ⟨x⟩

theorem cube_card (σ : Type) [Fintype σ] [DecidableEq σ] (s M : ℕ) :
    Fintype.card (Cube σ s M) = M^Fintype.card (Slot σ s) := by
  rw [Fintype.card_pi, Fintype.card_sigma]
  simp only [Fintype.card_fin,Finset.prod_pow_eq_pow_sum]

theorem card_le : Fintype.card (Box σ s M) ≤ M^Fintype.card (Slot σ s) :=
  (Fintype.card_le_of_injective _ coord_injective).trans_eq (cube_card ..)

theorem density (h : UniformMonomials σ s c₀ C N) :
    Fintype.card (Cube σ s M) ≤ c₀ ^ Fintype.card (Root σ s) * Fintype.card (Box σ s M) := by
  let X (x : Cube σ s M) : Cube σ s M :=
    fun r => ⟨c₀*((x r).val/c₀),(Nat.mul_div_le ..).trans_lt (x r).isLt⟩
  have hx (x : Cube σ s M) : mask (X x) ∈ lattice σ s := by
    apply h.mem
    intro a
    change (c₀:ℤ) ∣ entry (mask (X x)) (.inr a)
    rw [entry_mask]
    exact_mod_cast dvd_mul_right c₀ ((x (.inr a)).val/c₀)
  let f : Cube σ s M → (Root σ s → Fin c₀) × Box σ s M := fun x =>
    ⟨fun r => ⟨(x r).val % c₀,Nat.mod_lt _ h.pos⟩,⟨X x,hx x⟩⟩
  have hf : Function.Injective f := by
    intro x y he
    funext r
    apply Fin.ext
    have he₁ : (x r).val % c₀ = (y r).val % c₀ := congrArg (fun q => (q.1 r).val) he
    have he₂ : c₀*((x r).val/c₀) = c₀*((y r).val/c₀) :=
      congrArg (fun q => (q.2.coord r).val) he
    exact (Nat.div_add_mod (x r).val c₀).symm.trans ((congrArg₂ (·+·) he₂ he₁).trans
      (Nat.div_add_mod (y r).val c₀))
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

def boundary (K : ℕ) (x : Cube σ s M) : Prop :=
  ∃ r, (x r).val < K*M^(step r-1) ∨ M^step r ≤ (x r).val + K*M^(step r-1)

private theorem cube_boundary_axis (K : ℕ) (r : Root σ s) :
    M * Nat.card {x : Cube σ s M //
      (x r).val < K*M^(step r-1) ∨ M^step r ≤ (x r).val + K*M^(step r-1)} ≤
      (2*K)*Fintype.card (Cube σ s M) := by
  classical
  let p : Fin (M^step r) → Prop := fun j =>
    j.val < K*M^(step r-1) ∨ M^step r ≤ j.val+K*M^(step r-1)
  have he : EvenFibers (fun x : Cube σ s M => x r) :=
    EvenFibers.of_prod (Equiv.piSplitAt r fun i => Fin (M^step i)) fun _ => rfl
  refine even_pull (p:=p) he ?_
  rw [Fintype.card_fin]
  apply (Nat.mul_le_mul_left _ (fin_boundary (M^step r) (K*M^(step r-1)))).trans
  exact le_of_eq (by rw [← mul_assoc 2 K _,mul_left_comm, mul_pow_sub_one (step_pos r).ne'])

private theorem cube_boundary (K : ℕ) :
    M * Nat.card {x : Cube σ s M // boundary K x} ≤
      (Fintype.card (Root σ s)*(2*K))*Fintype.card (Cube σ s M) := by
  have hc := card_exists_le (ι:=Root σ s) (κ:=Cube σ s M)
    (fun r x => (x r).val < K*M^(step r-1) ∨ M^step r ≤ (x r).val + K*M^(step r-1))
  refine (Nat.mul_le_mul_left M hc).trans ?_
  rw [Finset.mul_sum]
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_assoc] using
    Finset.sum_le_sum (s:=Finset.univ) (fun r _ => cube_boundary_axis (σ:=σ) (s:=s) (M:=M) K r)

def area (σ : Type) [Fintype σ] (s c₀ : ℕ) :=
  Fintype.card (Root σ s) * 2 * c₀ ^ Fintype.card (Root σ s)

theorem boundary_count (h : UniformMonomials σ s c₀ C N) (K : ℕ) :
    M * Nat.card {x : Box σ s M // boundary K x.coord} ≤
      area σ s c₀ * K * Fintype.card (Box σ s M) := by
  let f : {x : Box σ s M // boundary K x.coord} → {x : Cube σ s M // boundary K x} :=
    fun x => ⟨x.val.coord,x.property⟩
  have hi : Function.Injective f := fun _ _ e =>
    Subtype.ext (coord_injective (congrArg Subtype.val e))
  apply (Nat.mul_le_mul_left M (Nat.card_le_card_of_injective _ hi)).trans
  apply (cube_boundary K).trans
  apply (Nat.mul_le_mul_left _ (density h)).trans
  exact le_of_eq (by unfold area; ac_rfl)

theorem match_of_motion (h : UniformMonomials σ s c₀ C N) (hM : 0 < M)
    {f : Box σ s M → G σ s ℤ} (hi : Function.Injective f)
    (hf : ∀ x, f x ∈ lattice σ s) (hn : ∀ x, Near M K (f x) x.val) :
    Match f val ((area σ s c₀:ℝ)*K/M) := by
  refine Match.of_partial hi (fun x => boundary K x.coord) ?_ ?_
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast hM : (0:ℝ) < M),mul_comm]
    exact_mod_cast boundary_count h K
  · intro x hx
    apply exists_val (hf x)
    intro r
    have hr := hn x r
    rw [entry_val] at hr
    unfold boundary at hx
    push Not at hx
    specialize hx r
    omega

def cost (σ : Type) [Fintype σ] (s c₀ : ℕ) := area σ s c₀ * gain σ s + 1

private theorem enlarge {x y : Box σ s M → G σ s ℤ}
    (hf : Match x y ((area σ s c₀:ℝ)*(gain σ s*K:ℕ)/M)) :
    Match x y ((cost σ s c₀:ℝ)*K/M) := by
  obtain ⟨e,he⟩ := hf
  refine ⟨e,he.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (area σ s c₀ * gain σ s))
    (Nat.cast_nonneg _)

theorem match_left (h : UniformMonomials σ s c₀ C N) (hM : 0 < M)
    {g : G σ s ℤ} (hg : g ∈ lattice σ s) (hn : Near M K g 1) :
    Match (fun x : Box σ s M => g*x.val) val ((cost σ s c₀:ℝ)*K/M) := by
  apply enlarge
  apply match_of_motion h hM
  · exact (mul_right_injective g).comp val_injective
  · exact fun x => (lattice σ s).mul_mem hg x.mem
  · intro x; simpa using hn.mul_right x.bounded

theorem match_right (h : UniformMonomials σ s c₀ C N) (hM : 0 < M)
    {g : G σ s ℤ} (hg : g ∈ lattice σ s) (hn : Near M K g 1) :
    Match (fun x : Box σ s M => x.val*g) val ((cost σ s c₀:ℝ)*K/M) := by
  by_cases hK : K ≤ M
  · apply enlarge
    apply match_of_motion h hM
    · exact (mul_left_injective g).comp val_injective
    · exact fun x => (lattice σ s).mul_mem x.mem hg
    · exact fun x => hn.right_change x.bounded hK
  · refine ⟨Equiv.refl _,?_⟩
    have h₁ : (1:ℝ) ≤ (cost σ s c₀:ℝ)*K/M := by
      rw [le_div_iff₀ (by exact_mod_cast hM : (0:ℝ) < M),one_mul]
      exact_mod_cast (Nat.le_of_not_ge hK).trans (Nat.le_mul_of_pos_left _
        (show 0 < cost σ s c₀ from Nat.succ_pos _))
    apply le_trans _ (le_mul_of_one_le_left (Nat.cast_nonneg _) h₁)
    rw [← Nat.card_eq_fintype_card]
    exact Nat.cast_le.mpr (Finite.card_subtype_le _)

end Box

omit [Fintype σ] [DecidableEq σ] in
theorem Near.rescale {g h : G σ s ℤ} {T A : ℕ} (hn : Near T K g h) (hA : 0 < A)
    (hT : T ≤ A*M) : Near M (K*A^s) g h := by
  intro r
  apply (hn.mono hT le_rfl r).trans
  rw [mul_pow,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA
    ((Nat.sub_le ..).trans (step_le r))))

theorem match_offset (h : UniformMonomials σ s c₀ C N) (hM : 0 < M)
    {g : G σ s ℤ} {T A : ℕ} (hg : g ∈ lattice σ s) (hb : Bounded T g)
    (hi : Bounded T g⁻¹) (d : Direction σ s) (j : ℤ) (hj : j.natAbs ≤ T)
    (hA : 0 < A) (hT : T ≤ A*M) :
    Match (fun x : Box σ s M => x.val*g*line d j) (fun x => x.val*g)
      ((Box.cost σ s c₀:ℝ)*((gain σ s*(gain σ s*j.natAbs))*A^s:ℕ)/M) := by
  have hn := ((bounded_line d j le_rfl).near hj).conjugate hb hi hj
  have hm := Box.match_right h hM ((lattice σ s).mul_mem
    ((lattice σ s).mul_mem hg (line_mem d j)) ((lattice σ s).inv_mem hg)) (hn.rescale hA hT)
  simpa [mul_assoc] using hm.map (· * g)

end Singmaster.Transport
end

end Src242

section Src243

noncomputable section
namespace Singmaster.Transport
open Singmaster.Graph OAI.NumberTheory.ABC.Transport Real

def radius (L : ℝ) := ⌈exp L⌉₊

theorem radius_pos (L : ℝ) : 0 < radius L := Nat.ceil_pos.mpr (exp_pos _)
instance radius_neZero (L : ℝ) : NeZero (radius L) := ⟨(radius_pos _).ne'⟩

theorem exp_le_radius (L : ℝ) : exp L ≤ (radius L : ℝ) := Nat.le_ceil _

theorem radius_le {L : ℝ} (hL : 0 ≤ L) : (radius L : ℝ) ≤ exp (1+L) := by
  calc
    _ ≤ exp L+1 := (Nat.ceil_lt_add_one (exp_pos L).le).le
    _ ≤ (1+1)*exp L := by linarith only [one_le_exp hL]
    _ ≤ _ := by rw [exp_add]; exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le

theorem radius_mono : Monotone radius := fun _ _ h => Nat.ceil_mono (exp_monotone h)

theorem radius_add (X Y : ℝ) : radius (X+Y) ≤ radius X * radius Y := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul,exp_add]
  exact mul_le_mul (exp_le_radius _) (exp_le_radius _) (exp_pos _).le (Nat.cast_nonneg _)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s A c₀ C N : ℕ} [NeZero s]

abbrev Level (σ : Type) [Fintype σ] [DecidableEq σ] (s : ℕ) [NeZero s] (L : ℝ) :=
  Box σ s (radius L)

theorem log_card_level {L : ℝ} (hL : 0 ≤ L) :
    log (Fintype.card (Level σ s L)) ≤ Fintype.card (Slot σ s) * (1+L) := by
  have hc : 0 < (Fintype.card (Level σ s L):ℝ) := by exact_mod_cast Fintype.card_pos
  apply (log_le_iff_le_exp hc).mpr
  rw [exp_nat_mul]
  have hb : (Fintype.card (Level σ s L):ℝ) ≤ (radius L:ℝ)^Fintype.card (Slot σ s) := by
    exact_mod_cast Box.card_le
  exact hb.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (radius_le hL) _)

theorem log_alphabet {L B : ℝ} (hL : 1 ≤ L) (hB : 2*Fintype.card (Slot σ s)*L ≤ B) :
    log (Fintype.card (Level σ s L)) ≤ B := by
  apply (log_card_level (σ:=σ) (s:=s) (zero_le_one.trans hL)).trans
  calc
    _ ≤ (Fintype.card (Slot σ s):ℝ) * (2*L) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = _ := by ring
    _ ≤ _ := hB

theorem match_mono {ι α : Type} [Fintype ι] {x y : ι → α} {a b : ℝ}
    (hm : Match x y a) (hle : a ≤ b) : Match x y b := by
  obtain ⟨e,he⟩ := hm
  exact ⟨e,he.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))⟩

theorem scaled_ratio {L Y : ℝ} (hL : 0 ≤ L) (D : ℕ) :
    (D:ℝ)*radius L/radius Y ≤ (D:ℝ)*exp 1*exp (L-Y) := by
  calc
    _ ≤ (D:ℝ)*exp (1+L)/exp Y := by
      gcongr
      · exact radius_le hL
      · exact exp_le_radius _
    _ = _ := by rw [exp_add,exp_sub]; ring

theorem match_left_level (h : UniformMonomials σ s c₀ C N) {L Y : ℝ}
    (hL : 0 ≤ L) (hLY : L ≤ Y) {g : G σ s ℤ} (hg : g ∈ lattice σ s)
    (hb : Bounded (radius L) g) :
    Match (fun x : Level σ s Y => g*x.val) Box.val
      ((Box.cost σ s c₀:ℝ)*exp 1*exp (L-Y)) :=
  match_mono (Box.match_left h (radius_pos _) hg (hb.near (radius_mono hLY))) (scaled_ratio hL _)

theorem match_right_level (h : UniformMonomials σ s c₀ C N) {L Y : ℝ}
    (hL : 0 ≤ L) (hLY : L ≤ Y) {g : G σ s ℤ} (hg : g ∈ lattice σ s)
    (hb : Bounded (radius L) g) :
    Match (fun x : Level σ s Y => x.val*g) Box.val
      ((Box.cost σ s c₀:ℝ)*exp 1*exp (L-Y)) :=
  match_mono (Box.match_right h (radius_pos _) hg (hb.near (radius_mono hLY))) (scaled_ratio hL _)

def offsetCost (σ : Type) [Fintype σ] (s c₀ A : ℕ) : ℝ :=
  (Box.cost σ s c₀:ℝ) * (gain σ s:ℝ)^2 * (A:ℝ)^s * exp (s:ℝ)

omit [DecidableEq σ] [NeZero s] in
theorem scaled_offset {L d J : ℝ} (hd : 0 ≤ d) {j : ℤ} (hj : (j.natAbs:ℝ) ≤ exp J) :
    (Box.cost σ s c₀:ℝ) *
        ((gain σ s*(gain σ s*j.natAbs))*(A*radius d)^s:ℕ) / radius L ≤
      offsetCost σ s c₀ A * exp (J + s*d - L) := by
  push_cast
  calc
    _ ≤ (Box.cost σ s c₀:ℝ) *
        ((gain σ s:ℝ)*(gain σ s*exp J)*((A:ℝ)*exp (1+d))^s) / exp L := by
      gcongr
      · exact radius_le hd
      · exact exp_le_radius _
    _ = _ := by
      rw [mul_pow, ← exp_nat_mul, mul_add (s:ℝ) 1 d, mul_one, exp_add,
        exp_sub,exp_add]
      unfold offsetCost; ring

theorem match_offset_level (h : UniformMonomials σ s c₀ C N) (hA : 0 < A)
    {L d J : ℝ} (hd : 0 ≤ d) (hJ : J ≤ L+d)
    {g : G σ s ℤ} (hg : g ∈ lattice σ s) (hb : Bounded (A*radius (L+d)) g)
    (hi : Bounded (A*radius (L+d)) g⁻¹) (i : Direction σ s) (j : ℤ)
    (hj : (j.natAbs:ℝ) ≤ exp J) :
    Match (fun x : Level σ s L => x.val*g*line i j) (fun x => x.val*g)
      (offsetCost σ s c₀ A * exp (J + s*d - L)) := by
  have ht : A * radius (L+d) ≤ A*radius d * radius L := by
    rw [mul_assoc, mul_comm (radius d)]
    exact Nat.mul_le_mul_left _ (radius_add _ _)
  have hle : j.natAbs ≤ A * radius (L+d) := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ hA)
    exact_mod_cast (hj.trans (exp_monotone hJ)).trans (exp_le_radius _)
  exact match_mono (match_offset h (radius_pos _) hg hb hi i j hle
    (Nat.mul_pos hA (radius_pos _)) ht) (scaled_offset hd hj)

def gap (s : ℕ) (L : ℝ) := L/(8*s)

theorem match_expansion_offset {n : ℕ} (h : UniformMonomials σ s c₀ C N) (hA : 0 < A)
    {L d : ℝ} (hL : 0 ≤ L) (hd₀ : d ≤ 15*L/16)
    {g : G σ s ℤ} (P : Path g 1 (A*radius (L+gap s L)) n)
    (k : ℕ) (i : Direction σ s) (j : ℤ) (hj : (j.natAbs:ℝ) ≤ exp (d+L/16)) :
    Match (fun x : Level σ s L => x.val*P.mask k*line i j) (fun x => x.val*P.mask k)
      (offsetCost σ s c₀ A * exp d * exp (-13*L/16)) := by
  have hd : 0 ≤ gap s L := by unfold gap; positivity
  have e : (d+L/16) + s*gap s L - L = d+ -13*L/16 := by
    have hs : (0:ℝ) < s := by exact_mod_cast NeZero.pos s
    unfold gap; field_simp; ring
  rw [mul_assoc,← exp_add,← e]
  exact match_offset_level h hA hd (by linarith) (P.integral k) (P.prefix_bound k)
    (P.inverse_bound k) i j hj

theorem match_repair_offset (h : UniformMonomials σ s c₀ C N)
    {L : ℝ} (hL : 0 ≤ L) {g : G σ s ℤ} (hg : g ∈ lattice σ s)
    (hb : Bounded (radius L) g) (hi : Bounded (radius L) g⁻¹)
    (i : Direction σ s) (j : ℤ) (hj : (j.natAbs:ℝ) ≤ exp (L/2)) :
    Match (fun x : Level σ s L => x.val*g*line i j) (fun x => x.val*g)
      (offsetCost σ s c₀ 1 * exp (-L/2)) := by
  have hm := match_offset_level (L:=L) h (A:=1) one_pos (d:=0) le_rfl
    (J:=L/2) (by linarith) hg (by simpa) (by simpa) i j hj
  rwa [show L/2 + s*(0:ℝ) - L = -L/2 by ring] at hm

end Singmaster.Transport
end

end Src243

section Src244

noncomputable section
namespace Singmaster.Transport

open Singmaster.Graph
open OAI.NumberTheory.ABC.Witt Filter

structure Profile (σ : Type) [Fintype σ] (s : ℕ) where
  q : ℕ
  a : ℝ
  enough : W₀ σ s ≤ q
  pos : 0 < a
  small : a ≤ 1/4

variable {R D E σ : Type} [CommRing R] [Fintype σ] {s p : ℕ} [NeZero s]
  [Fact p.Prime] {P : Profile σ s} [Fintype D] [Fintype E]

abbrev Wig (σ : Type) (s p : ℕ) [NeZero s] [Fact p.Prime] :=
  G σ s (W p s (ZMod p))

def castMask (p : ℕ) [Fact p.Prime] : G σ s ℤ →* Wig σ s p :=
  Graph.map (Int.castRingHom _)

def Profile.view (P : Profile σ s) (g : Wig σ s p) (x : D → G σ s ℤ) (j : D) :=
  sectionAt P.q P.a (g * castMask p (x j))

structure Works (P : Profile σ s) (x y : D → G σ s ℤ)
    (A : Matrix D D R) (h r : ℝ) : Prop extends Design A h where
  sends : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : R →+* ZMod p) (g : Wig σ s p),
    Sends f (P.view g x) (P.view g y) A r

namespace Works
variable {h k r t : ℝ} {x y z : D → G σ s ℤ} {A C : Matrix D D R}

theorem mono (w : Works P x y A h r) (hc : h ≤ k) (hl : r ≤ t) :
    Works P x y A k t := by
  refine ⟨w.toDesign.mono hc, ?_⟩
  filter_upwards [w.sends] with p hp
  intro _ f g
  exact (hp f g).mono hl

theorem trans [IsDomain R] (w : Works P x y A h r) (v : Works P y z C k t) :
    Works P x z (C*A) (h+k) (r+t) := by
  refine ⟨w.toDesign.trans v.toDesign, ?_⟩
  filter_upwards [w.sends,v.sends] with p hw hv
  intro _ f g
  exact (hw f g).trans (hv f g)

theorem reindex [IsDomain R] (w : Works P x y A h r) (e e' : E ≃ D) :
    Works P (x ∘ e) (y ∘ e') (A.submatrix e' e) h r := by
  refine ⟨w.toDesign.reindex e e', ?_⟩
  filter_upwards [w.sends] with p hw
  intro _ f g
  exact (hw f g).reindex e e'

theorem left (w : Works P x y A h r) (a : G σ s ℤ) :
    Works P (fun i => a * x i) (fun i => a * y i) A h r := by
  refine ⟨w.toDesign, ?_⟩
  filter_upwards [w.sends] with p hw
  intro _ f g
  have e (x : D → G σ s ℤ) :
      P.view g (fun i => a*x i) = P.view (g * castMask p a) x := by
    funext i
    simp only [Profile.view,map_mul,mul_assoc]
  rw [e x,e y]
  exact hw f _

theorem block [IsDomain R] [DecidableEq E] {M : E → Matrix D D R}
    {x y : D × E → G σ s ℤ}
    (w : ∀ e, Works P (fun j => x (j,e)) (fun j => y (j,e)) (M e) h r) :
    Works P x y (Matrix.blockDiagonal M) h r := by
  refine ⟨Design.block fun e => (w e).toDesign, ?_⟩
  filter_upwards [eventually_all.mpr fun e => (w e).sends] with p hp
  intro _ f g
  exact Sends.block (x:=P.view g x) (y:=P.view g y) (Q:=M) (fun e => hp e f g)

theorem first [IsDomain R] [DecidableEq E] {M : E → Matrix D D R}
    {x y : E × D → G σ s ℤ}
    (w : ∀ e, Works P (fun j => x (e,j)) (fun j => y (e,j)) (M e) h r) :
    Works P x y (firstBlock M) h r := by
  refine ⟨Design.first fun e => (w e).toDesign, ?_⟩
  filter_upwards [eventually_all.mpr fun e => (w e).sends] with p hp
  intro _ f g
  exact Sends.first (x:=P.view g x) (y:=P.view g y) (A:=M) (fun e => hp e f g)

theorem except [Nontrivial R] [DecidableEq D] (P : Profile σ s) (bad : D → Prop)
    (he : ∀ j, ¬ bad j → x j = y j)
    (hb : (Nat.card {j // bad j}:ℝ) ≤ r * Fintype.card D) :
    Works P x y (1 : Matrix D D R) 0 r := by
  refine ⟨Design.one,Eventually.of_forall fun p _ f g => ?_⟩
  apply Sends.except f bad _ hb
  intro j hj
  simp only [Profile.view,he j hj]

theorem one [Nontrivial R] [DecidableEq D] (P : Profile σ s) (x : D → G σ s ℤ) :
    Works P x x (1 : Matrix D D R) 0 0 :=
  except P (fun _ => False) (fun _ _ => rfl) (by simp)

theorem perm [IsDomain R] [DecidableEq D] (P : Profile σ s) (e : Equiv.Perm D)
    (h : (Nat.card {j // x j ≠ y (e j)}:ℝ) ≤ r * Fintype.card D) :
    Works P x y (shuffle R e) 0 r := by
  refine ⟨shuffle_design e,Eventually.of_forall fun p _ f g => ?_⟩
  apply shuffle_sends f e _ _ h
  intro j hj
  simp only [Profile.view,not_not.mp hj]

end Works
end Singmaster.Transport
end

end Src244

section Src245

noncomputable section
namespace Singmaster.Transport
open Singmaster.Graph
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Witt Filter
open Real (exp)
open scoped Classical

variable {R S D E σ : Type} [CommRing R] [CommRing S] [Fintype σ] [DecidableEq σ]
  {s m ν b L : ℕ} [NeZero s] {P : Profile σ s} {T W₁ ω ε : ℝ}

def Copies (L b : ℕ) (A C : Matrix D D R) : Prop :=
  ∀ (S : Type) [CommRing S] (f : R →+* S), (L:S)^b = 0 → A.map f = C.map f

namespace Copies
variable {A A' C C' : Matrix D D R}

theorem refl (L b : ℕ) (A : Matrix D D R) : Copies L b A A := fun _ _ _ _ => rfl

theorem trans [Fintype D] (h : Copies L b A C) (h' : Copies L b A' C') :
    Copies L b (A'*A) (C'*C) := by
  intro S _ f hp
  rw [Matrix.map_mul,Matrix.map_mul,h S f hp,h' S f hp]

theorem reindex (h : Copies L b A C) (e e' : E → D) :
    Copies L b (A.submatrix e' e) (C.submatrix e' e) := by
  intro S _ f hp
  exact congrArg (fun M => M.submatrix e' e) (h S f hp)

theorem block [DecidableEq E] {A C : E → Matrix D D R}
    (h : ∀ e, Copies L b (A e) (C e)) :
    Copies L b (Matrix.blockDiagonal A) (Matrix.blockDiagonal C) := by
  intro S _ f hp
  rw [Matrix.blockDiagonal_map _ _ (map_zero f),Matrix.blockDiagonal_map _ _ (map_zero f)]
  exact congrArg Matrix.blockDiagonal (funext fun e => h e S f hp)

theorem first [DecidableEq E] {A C : E → Matrix D D R}
    (h : ∀ e, Copies L b (A e) (C e)) :
    Copies L b (firstBlock A) (firstBlock C) :=
  (block h).reindex (Equiv.prodComm ..) (Equiv.prodComm ..)

end Copies

def residues (L b : ℕ) (z : ℤ) (l : ℕ) : ℤ :=
  if l = 0 then 1 else z^l % ((L^b:ℕ):ℤ)

@[simp] theorem residues_zero (L b : ℕ) (z : ℤ) : residues L b z 0 = 1 := by simp [residues]

theorem natAbs_residue {N : ℕ} (hN : 0 < N) (z : ℤ) : (z % (N:ℤ)).natAbs ≤ N := by
  have hn : 0 < (N:ℤ) := by exact_mod_cast hN
  have he := Int.emod_lt_of_pos z hn
  have he' := Int.natAbs_of_nonneg (Int.emod_nonneg z hn.ne')
  omega

theorem residues_size (hL : 0 < L) (b : ℕ) (z : ℤ) (l : ℕ) :
    (residues L b z l).natAbs ≤ L^b := by
  rw [residues]
  split
  · simpa using (show 1 ≤ L^b from pow_pos hL b)
  · exact natAbs_residue (pow_pos hL b) _

theorem residues_cast (z : ℤ) (l : ℕ) (h : (L:S)^b = 0) :
    (residues L b z l : S) = (z:S)^l := by
  rw [residues]
  split
  · subst l; simp
  · have e := congrArg (Int.castRingHom S) (Int.emod_add_mul_ediv (z^l) ((L^b:ℕ):ℤ))
    simpa only [map_add,map_mul,map_natCast,Nat.cast_pow,h,zero_mul,add_zero,map_pow,
      Int.coe_castRingHom] using e

def lineBlock (d : Direction σ s) (z : ℤ) (g : G σ s ℤ) (i : Hermite.Slot m ν) :=
  g * line d (z+i.1.val)

def plainLine (R : Type) [CommRing R] (m ν : ℕ) (z : ℤ) :
    Matrix (Hermite.Slot m ν) (Hermite.Slot m ν) R :=
  Hermite.matrix (z:R)

def repairLine (R : Type) [CommRing R] (m ν L b : ℕ) (z z' : ℤ) :
    Matrix (Hermite.Slot m ν) (Hermite.Slot m ν) R :=
  Axis.corrected b (fun l => (residues L b (z'-z) l : R)) (z:R)

theorem repairLine_copies {z z' : ℤ} (hd : (L:ℤ) ∣ z'-z) :
    Copies L b (repairLine R m ν L b z z') (plainLine R m ν z') := by
  intro S _ f h
  rw [repairLine,Axis.corrected_map,plainLine,Hermite.matrix_map,map_intCast,map_intCast]
  apply Axis.corrected_eq_matrix
  · rw [← Int.cast_sub]
    obtain ⟨k,hk⟩ := hd
    rw [hk,Int.cast_mul,mul_pow,Int.cast_natCast,h,zero_mul]
  · intro l _
    rw [Function.comp_apply,map_intCast,← Int.cast_sub]
    exact residues_cast _ _ h

def axisCost (m ν : ℕ) (T : ℝ) : ℝ := 6*m*ν*(T+1)

theorem norm_int (f : ℤ →+* ℂ) (z : ℤ) : ‖f z‖ = (z.natAbs:ℝ) := by
  rw [show f = Int.castRingHom ℂ by exact Subsingleton.elim _ _,Int.coe_castRingHom,
    Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs, Int.cast_natCast]

theorem integer_design [CharZero R] {z : ℤ} {w : ℕ → ℤ}
    (hb : 0 < b) (hw : w 0 = 1) (hν : b ≤ ν)
    (hT : 0 ≤ T) (hm : m ≤ exp T) (hz : z.natAbs ≤ exp T)
    (hW : ∀ l < b, (w l).natAbs ≤ exp W₁) :
    Design (Axis.corrected (m:=m) (ν:=ν) b (fun l => (w l:R)) (z:R)) (W₁+axisCost m ν T) := by
  have hsmall : (Axis.Op.mk z 1 b w).Small m ν T W₁ := by
    refine ⟨one_ne_zero,hb,hw,hν,hT,hm,fun f => ?_,fun f => ?_,fun f l hl => ?_⟩
    · rw [norm_int]; exact hz
    · simpa using Real.one_le_exp hT
    · rw [norm_int]; exact hW l hl
  have h := Axis.Op.design (Int.castRingHom ℚ) (RingHom.injective_int _) hsmall
  have h' := h.map (Int.castRingHom R) (RingHom.injective_int _)
  change Design ((Axis.clear (m:=m) (ν:=ν) b w z 1).map (Int.castRingHom R)) _ at h'
  rw [Axis.map_clear,map_one] at h'
  have e := Axis.clear_eq (m:=m) (ν:=ν) b (fun l => (w l:R)) (z:R) 1
  rw [one_mul,one_pow,one_smul] at e
  rw [← e]
  exact h'

theorem plain_design [CharZero R] {z : ℤ} (hν : 0 < ν)
    (hT : 0 ≤ T) (hm : m ≤ exp T) (hz : z.natAbs ≤ exp T) :
    Design (plainLine R m ν z) (axisCost m ν T) := by
  have h := integer_design (R:=R) (w:=fun _ => 1) (W₁:=0) one_pos rfl hν
    hT hm hz (by simp)
  rw [zero_add,Axis.corrected_eq_matrix (z':=(z:R)) (by simp) (by intro l hl; obtain rfl : l = 0 := (by omega); simp)] at h
  exact h

theorem repair_design [CharZero R] {z z' : ℤ} (hL : 0 < L) (hb : 0 < b) (hν : b ≤ ν)
    (hT : 0 ≤ T) (hm : m ≤ exp T) (hz : z.natAbs ≤ exp T)
    (hW : (L:ℝ)^b ≤ exp W₁) :
    Design (repairLine R m ν L b z z') (W₁+axisCost m ν T) := by
  apply integer_design hb (residues_zero ..) hν hT hm hz
  intro l _
  exact le_trans (by exact_mod_cast residues_size hL b (z'-z) l) hW

variable {p : ℕ} [Fact p.Prime]

theorem view_line (P : Profile σ s) (g : Wig σ s p) (a : G σ s ℤ) (d : Direction σ s)
    (z : ℤ) :
    P.view g (lineBlock (m:=m) (ν:=ν) d z a) =
    fun j => sectionAt P.q P.a (g * castMask p a * line d ((z:OAI.NumberTheory.ABC.Witt.W p s (ZMod p)) + j.1.val)) := by
  funext j
  simp only [Profile.view,castMask,lineBlock,map_mul,map_line,map_add,map_natCast,Int.coe_castRingHom,mul_assoc]

theorem plain_works [CharZero R] {z : ℤ} (d : Direction σ s) (a : G σ s ℤ)
    (hfit : Fit σ s 1 P.q m ν P.a ω) (hν : 0 < ν)
    (hT : 0 ≤ T) (hm : m ≤ exp T) (hz : z.natAbs ≤ exp T) :
    Works P (lineBlock d 0 a) (lineBlock d z a)
      (plainLine R m ν z) (axisCost m ν T) (loss σ s P.a ω) := by
  refine ⟨plain_design hν hT hm hz, ?_⟩
  filter_upwards [eventually_ge_atTop m] with p hp
  intro _ f g
  rw [view_line,view_line]
  unfold Sends
  rw [plainLine,Hermite.matrix_map,map_intCast]
  have h := line_move hfit hp (g * castMask p a) d (z:W p s (ZMod p))
  simp only [Int.cast_zero,zero_add,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,map_intCast]
    at h ⊢
  exact h

theorem repair_works [CharZero R] {z z' : ℤ} (d : Direction σ s) (a : G σ s ℤ)
    (hfit : Fit σ s 1 P.q m ν P.a ω) (hL : 0 < L) (hb : 0 < b) (hν : b ≤ ν)
    (hT : 0 ≤ T) (hm : m ≤ exp T) (hz : z.natAbs ≤ exp T)
    (hW : (L:ℝ)^b ≤ exp W₁) (he : (b:ℝ) ≤ ε*ν) :
    Works P (lineBlock d 0 a) (lineBlock d z a)
      (repairLine R m ν L b z z') (W₁+axisCost m ν T) (loss σ s P.a ω + dimCap σ s P.a*ε) := by
  refine ⟨repair_design hL hb hν hT hm hz hW, ?_⟩
  filter_upwards [eventually_ge_atTop m] with p hp
  intro _ f g
  rw [view_line,view_line]
  unfold Sends
  rw [repairLine,Axis.corrected_map,map_intCast]
  have h := line_move hfit hp (g * castMask p a) d (z:W p s (ZMod p))
  simp only [Int.cast_zero,zero_add,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,map_intCast]
    at h ⊢
  exact Axis.corrected_leak_rate (y:=fun j : Fin m => sectionAt P.q P.a
    (g * castMask p a * line d ((z:W p s (ZMod p)) + j.val))) _
    (r:=loss σ s P.a ω) h he (card_V_le_B P.pos P.enough)

end Singmaster.Transport
end

end Src245

section Src246

noncomputable section
namespace Singmaster.Transport
open Singmaster.Graph
open OAI.NumberTheory.ABC.Transport
open Real (exp)

structure Geometry (σ : Type) [Fintype σ] [DecidableEq σ] (s : ℕ) [NeZero s] where
  c₀ : ℕ
  C : ℕ
  N : ℕ
  basis : UniformMonomials σ s c₀ C N
  A : ℕ
  n : ℕ
  factor_pos : 0 < A
  path : ∀ M : ℕ, 0 < M → ∀ g ∈ lattice σ s, Bounded M g →
    Nonempty (Path g 1 (A*M) n)
  Ar : ℕ
  nr : ℕ
  repair_pos : 0 < Ar
  repair : ∀ L M : ℕ, 0 < L → 0 < M → L.Coprime c₀ →
    ∀ (u v : G σ s ℤ), u ∈ lattice σ s → v ∈ lattice σ s → Bounded M u → Bounded M v →
      reduce (L^(2*s-1)) u = reduce (L^(2*s-1)) v →
      ∃ Q : Path (u⁻¹*v) L (Ar*M) nr, ∀ k,
        Bounded ((gain σ s+1)*(Ar*M)) (u*Q.mask k)

theorem exists_geometry (σ : Type) [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (s : ℕ) [NeZero s] : Nonempty (Geometry σ s) := by
  obtain ⟨c₀,C,N,h⟩ := exists_uniform_monomials σ s
  obtain ⟨A,n,hA,hp,-⟩ := h.paths_both
  obtain ⟨Ar,nr,hr,hw⟩ := h.repair_paths
  exact ⟨c₀,C,N,h,A,n,hA,hp,Ar,nr,hr,hw⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} [NeZero s] {P : Profile σ s}

structure Mesh (P : Profile σ s) where
  m : ℕ
  ν : ℕ
  ω : ℝ
  fit : Fit σ s 1 P.q m ν P.a ω
  nodes : 0 < m
  orders : 0 < ν

abbrev Mesh.Slots (I : Mesh P) := Hermite.Slot I.m I.ν

instance (I : Mesh P) : Nonempty I.Slots :=
  ⟨⟨⟨0,I.nodes⟩,⟨0,I.orders⟩⟩⟩

def Mesh.fee (I : Mesh P) (T : ℝ) := axisCost I.m I.ν T
def Mesh.err (I : Mesh P) := loss σ s P.a I.ω

structure Window (P : Profile σ s) where
  geom : Geometry σ s
  mesh : Mesh P
  B : ℝ
  Bpos : 0 ≤ B
  M : ℕ
  Mpos : 0 < M
  big : gain σ s * ((gain σ s+1)*(geom.Ar*M)) ≤ radius B
  margin : (mesh.m:ℝ) ≤ exp (B/2)
  T : ℝ
  Tpos : 0 ≤ T
  steps : (geom.Ar*M:ℕ) ≤ exp T
  nodes : (mesh.m:ℝ) ≤ exp T
  b : ℕ
  bpos : 0 < b
  bmax : b ≤ mesh.ν
  ε : ℝ
  precision : (b:ℝ) ≤ ε*mesh.ν
  W : ℝ
  Wpos : 0 ≤ W

namespace Window
variable (w : Window P)

abbrev H := Level σ s w.B
abbrev Pad := w.mesh.Slots × w.H

def edge (g : G σ s ℤ) (i : w.Pad) := i.2.val * g

def offset := offsetCost σ s w.geom.c₀ 1 * exp (-w.B/2)
def layerLoss := w.mesh.err + dimCap σ s P.a*w.ε + 2*w.offset
def layerCost := w.W + w.mesh.fee w.T
def err := w.geom.nr * w.layerLoss
def fee := w.geom.nr * w.layerCost

structure Allowed (L : ℕ) : Prop where
  pos : 0 < L
  coprime : L.Coprime w.geom.c₀
  cost : (L:ℝ)^w.b ≤ exp w.W

structure End (g : G σ s ℤ) : Prop where
  mem : g ∈ lattice σ s
  small : Bounded w.M g

theorem offset_match (u : G σ s ℤ) (hu : u ∈ lattice σ s)
    (hs : Bounded ((gain σ s+1)*(w.geom.Ar*w.M)) u)
    (d : Direction σ s) (j : Fin w.mesh.m) :
    Match (fun h : w.H => h.val*u*line d (j.val:ℤ)) (fun h => h.val*u) w.offset := by
  have he : ((j.val:ℤ).natAbs:ℝ) ≤ exp (w.B/2) := by
    rw [Int.natAbs_natCast]
    exact (Nat.cast_le.mpr j.isLt.le).trans w.margin
  exact match_repair_offset w.geom.basis w.Bpos hu (hs.mono ((gain_ge ..).trans w.big))
    (hs.inv.mono w.big) d _ he

theorem offset_nonneg : 0 ≤ w.offset := by unfold offset offsetCost; positivity

theorem fee_nonneg : 0 ≤ w.fee := by
  have := w.Tpos
  have := w.Wpos
  unfold fee layerCost Mesh.fee axisCost
  positivity

theorem layerLoss_nonneg : 0 ≤ w.layerLoss := by
  have he : 0 ≤ w.ε := by
    by_contra! hn
    have hv : (0:ℝ) < w.mesh.ν := by exact_mod_cast w.mesh.orders
    exact (mul_neg_of_neg_of_pos hn hv).not_ge ((Nat.cast_nonneg _).trans w.precision)
  have hw := w.mesh.fit.nonneg
  have ha := P.pos
  have hc := w.offset_nonneg
  unfold layerLoss Mesh.err loss dimCap Graph.cap
  positivity

theorem err_nonneg : 0 ≤ w.err :=
  mul_nonneg (Nat.cast_nonneg _) w.layerLoss_nonneg

end Window
end Singmaster.Transport
end

end Src246

section Src247

noncomputable section
namespace Singmaster.Transport

open Singmaster.Graph
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Witt Filter
open scoped Classical

variable {σ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R]
  {s : ℕ} [NeZero s] {P : Profile σ s}

theorem first_one {D E : Type} [DecidableEq D] [DecidableEq E] :
    firstBlock (fun _ : E => (1 : Matrix D D R)) = 1 := by
  change (Matrix.blockDiagonal (1 : E → Matrix D D R)).submatrix
    (Equiv.prodComm _ _) (Equiv.prodComm _ _) = 1
  rw [Matrix.blockDiagonal_one,Matrix.submatrix_one_equiv]

omit [DecidableEq σ] in
theorem Works.pow [IsDomain R] {D : Type} [Fintype D] [DecidableEq D]
    {x : D → G σ s ℤ} {h r : ℝ} {A : Matrix D D R} (w : Works P x x A h r)
    (n : ℕ) : Works P x x (A^n) (n*h) (n*r) := by
  induction n with
  | zero => simpa using (Works.one (R:=R) P x)
  | succ n ih =>
    rw [pow_succ',Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact ih.trans w

namespace Window
variable (w : Window P)

def adjust (e : Fin w.mesh.m → Equiv.Perm w.H) : Equiv.Perm w.Pad :=
  Equiv.prodCongrRight (fun i : w.mesh.Slots => e i.1)

def padLine (R : Type) [CommRing R] : Matrix w.Pad w.Pad R :=
  Matrix.blockDiagonal (fun _ : w.H => plainLine R w.mesh.m w.mesh.ν 0)

def pad (R : Type) [CommRing R] : Matrix w.Pad w.Pad R :=
  w.padLine R ^ w.geom.nr

theorem pad_invariant (e : Fin w.mesh.m → Equiv.Perm w.H) :
    (w.padLine R).submatrix (w.adjust e).symm (w.adjust e).symm = w.padLine R := by
  ext ⟨⟨i,r⟩,a⟩ ⟨⟨j,t⟩,b⟩
  simp only [padLine,Matrix.submatrix_apply,Matrix.blockDiagonal_apply,adjust,
    Equiv.prodCongrRight_symm, Equiv.prodCongrRight_apply,Function.comp_apply]
  by_cases h : i = j
  · subst j; simp
  · have he : plainLine R w.mesh.m w.mesh.ν 0 (i,r) (j,t) = 0 := by
      rw [plainLine,Int.cast_zero]
      exact Hermite.fundamental_off _ _ h
    simp [he]

theorem padLine_works [CharZero R] [IsDomain R] (x : w.H → G σ s ℤ) :
    Works P (fun i : w.Pad => x i.2) (fun i => x i.2) (w.padLine R) w.layerCost 0 := by
  have h := plain_design (R:=R) (z:=0) w.mesh.orders w.Tpos w.nodes
    (by simpa using (Real.exp_pos w.T).le)
  refine ⟨(Design.block (fun _ : w.H => h)).mono (le_add_of_nonneg_left w.Wpos),?_⟩
  refine Eventually.of_forall ?_
  intro p _ f g
  apply Sends.sparse
  intro i j hne
  by_cases hij : i.2 = j.2
  · simp only [Profile.view,hij]
  · simp [padLine,Matrix.blockDiagonal_apply,hij] at hne

theorem pad_works [CharZero R] [IsDomain R] (x : w.H → G σ s ℤ) :
    Works P (fun i : w.Pad => x i.2) (fun i => x i.2) (w.pad R) w.fee 0 := by
  simpa only [mul_zero,pad,fee] using (w.padLine_works (R:=R) x).pow w.geom.nr

theorem pad_edge [CharZero R] [IsDomain R] (x : G σ s ℤ) :
    Works P (w.edge x) (w.edge x) (w.pad R) w.fee 0 :=
  w.pad_works (fun h => h.val*x)

end Window
end Singmaster.Transport
end

end Src247

section Src248

noncomputable section
namespace Singmaster.Transport.Window
open Singmaster.Graph OAI.NumberTheory.ABC.Transport
open scoped Classical

variable {σ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R] [CharZero R] [IsDomain R]
  {s L : ℕ} [NeZero s] {P : Profile σ s}
variable (w : Window P)

def displaced (u : G σ s ℤ) (d : Direction σ s) (z : ℤ) (i : w.Pad) :=
  lineBlock d z (i.2.val*u) i.1

omit [CharZero R] in
theorem entrance {u : G σ s ℤ} {d : Direction σ s}
    {e : Fin w.mesh.m → Equiv.Perm w.H}
    (he : ∀ j, (Nat.card {h : w.H // h.val*u*line d (j.val:ℤ) ≠ (e j h).val*u}:ℝ)
        ≤ w.offset * Fintype.card w.H) :
    Works P (w.edge u ∘ w.adjust e) (w.displaced u d 0) (1 : Matrix w.Pad w.Pad R)
      0 w.offset := by
  rw [← first_one]
  apply Works.first
  intro j
  refine Works.except P _ ?_ (he j.1)
  intro h hh
  simpa only [Function.comp_apply,edge,adjust,Equiv.prodCongrRight_apply,displaced,lineBlock,
    zero_add] using (not_not.mp hh).symm

omit [CharZero R] in
theorem exit {u : G σ s ℤ} {d : Direction σ s}
    {e : Fin w.mesh.m → Equiv.Perm w.H} (z : ℤ)
    (he : ∀ j, (Nat.card {h : w.H // h.val*u*line d (j.val:ℤ) ≠ (e j h).val*u}:ℝ)
        ≤ w.offset * Fintype.card w.H) :
    Works P (w.displaced u d z) (w.edge (u * line d z) ∘ w.adjust e)
      (1 : Matrix w.Pad w.Pad R) 0 w.offset := by
  rw [← first_one]
  apply Works.first
  intro j
  refine Works.except P _ ?_ (he j.1)
  intro h hh
  simp only [Function.comp_apply,edge,adjust,Equiv.prodCongrRight_apply,displaced,lineBlock]
  rw [add_comm,line_add,← mul_assoc,not_not.mp hh,mul_assoc]

theorem layer (hL : w.Allowed L) (u : G σ s ℤ) (hu : u ∈ lattice σ s)
    (hs : Bounded ((gain σ s+1)*(w.geom.Ar*w.M)) u)
    (d : Direction σ s) (z : ℤ) (hd : (L:ℤ) ∣ z) (hsz : z.natAbs ≤ w.geom.Ar*w.M) :
    ∃ A : Matrix w.Pad w.Pad R, Works P (w.edge u) (w.edge (u*line d z))
        A w.layerCost w.layerLoss ∧ Copies L w.b A (w.padLine R) := by
  choose e he using w.offset_match u hu hs d
  let T := repairLine R w.mesh.m w.mesh.ν L w.b z 0
  let M := Matrix.blockDiagonal (fun _ : w.H => T)
  have hz : (z.natAbs:ℝ) ≤ Real.exp w.T := (Nat.cast_le.mpr hsz).trans w.steps
  have mid : Works P (w.displaced u d 0) (w.displaced u d z) M
      w.layerCost (w.mesh.err + dimCap σ s P.a*w.ε) :=
    Works.block fun h => repair_works d (h.val*u) w.mesh.fit hL.pos w.bpos w.bmax
      w.Tpos w.nodes hz hL.cost w.precision
  let perm := (w.adjust e).symm
  refine ⟨M.submatrix perm perm,?_,?_⟩
  · have hd' := (((w.entrance he).trans mid).trans (w.exit z he)).reindex perm perm
    rw [Matrix.mul_one,Matrix.one_mul,zero_add,add_zero] at hd'
    have eq : w.offset + (w.mesh.err + dimCap σ s P.a*w.ε) + w.offset = w.layerLoss := by
      unfold layerLoss; ring
    rw [eq] at hd'
    simpa only [perm, Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using hd'
  · have hc : Copies L w.b T (plainLine R w.mesh.m w.mesh.ν 0) :=
      repairLine_copies (by rw [zero_sub]; exact dvd_neg.mpr hd)
    have hb : Copies L w.b M (w.padLine R) := Copies.block (fun _ => hc)
    have hr := hb.reindex perm perm
    rwa [show (w.padLine R).submatrix perm perm = w.padLine R from w.pad_invariant e] at hr

theorem walk (hL : w.Allowed L) {u v : G σ s ℤ} (hu : u ∈ lattice σ s)
    (Q : Path v L (w.geom.Ar*w.M) w.geom.nr)
    (hs : ∀ k, Bounded ((gain σ s+1)*(w.geom.Ar*w.M)) (u*Q.mask k))
    (k : ℕ) :
    ∃ A : Matrix w.Pad w.Pad R, Works P (w.edge u) (w.edge (u*Q.mask k))
        A (k*w.layerCost) (k*w.layerLoss) ∧ Copies L w.b A (w.padLine R ^ k) := by
  induction k with
  | zero =>
    rw [Q.start,mul_one,Nat.cast_zero,zero_mul,zero_mul,pow_zero]
    exact ⟨1,Works.one _ _,Copies.refl _ _ _⟩
  | succ k ih =>
    obtain ⟨A,ha,ha'⟩ := ih
    obtain ⟨C,hc,hc'⟩ := w.layer (R:=R) hL (u * Q.mask k)
      ((lattice σ s).mul_mem hu (Q.integral k)) (hs k)
      (Q.dir k) (Q.t k) (Q.step_dvd k) (Q.step_bound k)
    rw [Q.step_eq,← mul_assoc,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,pow_succ']
    exact ⟨C*A,ha.trans hc,ha'.trans hc'⟩

theorem repair (hL : w.Allowed L) {u v : G σ s ℤ} (hu : w.End u) (hv : w.End v)
    (he : reduce (L^(2*s-1)) u = reduce (L^(2*s-1)) v) :
    ∃ A : Matrix w.Pad w.Pad R,
      Works P (w.edge u) (w.edge v) A w.fee w.err ∧ Copies L w.b A (w.pad R) := by
  obtain ⟨Q,hs⟩ := w.geom.repair L w.M hL.pos w.Mpos hL.coprime
    u v hu.mem hv.mem hu.small hv.small he
  obtain ⟨A,ha,ha'⟩ := w.walk (R:=R) hL hu.mem Q hs w.geom.nr
  rw [Q.finish,mul_inv_cancel_left] at ha
  exact ⟨A,ha,ha'⟩

end Singmaster.Transport.Window
end

end Src248
