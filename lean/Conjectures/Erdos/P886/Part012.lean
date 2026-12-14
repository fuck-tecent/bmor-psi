import Conjectures.Erdos.P886.Part011

-- Arithmetic work from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Adapted to 4.36.0, using parts of the port at goldbach-proofs 4c30c74f242f249bc362662202547678ec81e5d3.
-- Short intervals application by Peilin Liu with OpenAI Codex.
-- Apache License, Version 2.0. Full sources and credits appear in P886.

-- From the 4.36.0 mathematical port, Part101Mask.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

private theorem mask_map_finset_prod {ι M N F : Type*} [CommMonoid M] [CommMonoid N] [FunLike F M N]
    [MonoidHomClass F M N] (g : F) (f : ι → M) (s : Finset ι) :
    g (∏ i ∈ s, f i) = ∏ i ∈ s, g (f i) := map_prod g f s

-- OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {Y J : Type}

section

variable [Finite I] [Finite J] [Finite X] [Finite Y]

namespace Raw
variable (K)

/-  Forgetting sites; as in Price.Width. -/
lemma label_drop {f : I → S} {g : J → S} (hs : Set.range g ⊆ Set.range f) [Nonempty X] :
    (label K f X).obj.Res (label K g X).obj := by
  rcases isEmpty_or_nonempty J with h|h
  · refine Obj.Res.pure (label_ne _ _ _) ?_
    exact ((Layout.shared g X).pure_const (1 : K)).congr (by
      intro x
      change _ = shared _ _ _ x
      simp [shared])
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply Obj.res_obj.mpr
  change (Layout.shared f X).Res (shared I X K) _ (shared J X K)
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : K) else 0)

lemma label_inj (f : I → S) (e : X ↪ Y) :
    (label K f Y).obj.Res (label K f X).obj := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  apply Obj.res_obj.mpr
  change (Layout.shared f Y).Res (shared I Y K) _ (shared I X K)
  have k : shared I X K = fun a => shared I Y K (fun i => e (a i)) := by
    ext; simp [shared]
  rw [k]
  exact Layout.res_pull _ hf

lemma label_le_bits (f : I → S) [Nonempty X] [Nonempty Y] (h : bits X ≤ bits Y) :
    (label K f Y).obj.Res (label K f X).obj := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact label_inj _ _ e

lemma edge_label (a b : S) :
    (edge K a b X).obj = (label K (fun i : Bool => if i then b else a) X).obj := by
  refine (obj_eq.mpr (.inl ⟨Equiv.boolArrowEquivProd X, ?_, ?_⟩)).symm
  · exact fun _ _ _ h => ⟨h false,h true⟩
  · intro x
    change shared Bool X K x = wire X K (x false,x true)
    simp [shared, wire, eq_comm]

lemma edge_symm (a b : S) :
    (edge K a b X).obj = (edge K b a X).obj := by
  refine obj_eq.mpr (.inl ⟨Equiv.prodComm _ _, fun _ _ _ h => ⟨h.2,h.1⟩, ?_⟩)
  rintro ⟨x,y⟩
  change wire X K (x,y) = wire X K (y,x)
  simp [wire, eq_comm]

end Raw
end

lemma bits_two : bits (Fin 2) = 1 := by norm_num [bits]

namespace Price

variable [Finite I] [Finite J] [Finite X] (p : Price K S)

lemma width_mono {f : I → S} {g : J → S} (h : Set.range f ⊆ Set.range g) :
    p.width f ≤ p.width g :=
  p.res (Raw.label_drop _ h)

lemma d_width (g : I → S) (i j : I) : p.d (g i) (g j) ≤ p.width g := by
  rw [d,Raw.edge_label]
  refine p.width_mono ?_
  rintro _ ⟨b,rfl⟩
  dsimp only
  split <;> exact Set.mem_range_self _

lemma d_symm (a b) : p.d a b = p.d b a := by
  rw [d,d,Raw.edge_symm]

/-  Width is price per bit (adapt Profile.sh_eq). -/
lemma label [Nonempty X] (g : I → S) :
    p (Raw.label K g X).obj = p.width g * bits X := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := exists_nat_gt
    (p.width g / |p (Raw.label K g X).obj - p.width g * bits X|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n * bits X⌋₊
  have lo : (m:ℝ) ≤ n * bits X :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi : n * bits X ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have h1 : m * p.width g ≤ n * p (Raw.label K g X).obj := by
    rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
    apply p.res
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  have h2 : n * p (Raw.label K g X).obj ≤ ↑(m + 1 : ℕ) * p.width g := by
    rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
    apply p.res
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1, h2, mul_le_mul_of_nonneg_right lo (p.width_nonneg g),
    mul_le_mul_of_nonneg_right hi (p.width_nonneg g)]

lemma edge [Nonempty X] (a b : S) :
    p (Raw.edge K a b X).obj = p.d a b * bits X := by
  rw [d,Raw.edge_label,Raw.edge_label,p.label]
  rfl

end Price

/-! ### Shared selection -/

/-  Supply a sum by a common source and a shared label. -/
lemma Raw.select [Finite I] [Finite X] [Fintype J] [Nonempty J]
    (g : I → S) (r : Raw K S) (hr : r.lay.supp ⊆ Set.range g)
    (L : Layout S X) (hL : L.supp ⊆ Set.range g)
    (u : J → X → K) (hu : ∀ j, r.obj.Res (Raw.of L (u j)).obj) :
    (r.obj * (Raw.label K g J).obj).Res (Raw.of L (∑ j, u j)).obj := by
  let s := (Set.finite_range g).toFinset
  have e : (s : Set S) = Set.range g := Set.Finite.coe_toFinset _
  have sub : Set.range (fun i : s => (i : S)) ⊆ Set.range g := by
    rintro _ ⟨i,rfl⟩
    rw [← e]
    exact i.2
  refine ((Obj.Res.refl _).mul (Raw.label_drop _ sub)).trans ?_
  rw [← Raw.prod_obj, Obj.res_obj, show ∑ j, u j = fun x => ∑ j, u j x by ext; simp]
  exact Layout.res_sum_shared s (hr.trans (le_of_eq e.symm)) (hL.trans (le_of_eq e.symm))
    (fun j => Obj.res_obj.mp (hu j))

lemma Raw.format [Finite I] (g : I → S) (r : Raw K S) [Nonempty r.X]
    (hr : r.lay.supp ⊆ Set.range g) :
    (label K g r.X).obj.Res r.obj := by
  let := Fintype.ofFinite r.X
  let u (x y : r.X) := (if y = x then (1:K) else 0) * r.val x
  have h (x) : (Raw.one K S).obj.Res (Raw.of r.lay (u x)).obj :=
    Obj.Res.pure one_ne_zero ((Layout.pure_eq r.lay.local_id
      (r.lay.local_const _ x)).mul (r.lay.pure_const _))
  have e : ∑ x, u x = r.val := by ext; simp [u]
  have a := Raw.select g (Raw.one K S) (by
      rintro _ ⟨x,y,n⟩
      exact (n trivial).elim) r.lay hr u h
  rw [one_obj,one_mul,e] at a
  exact a

lemma Price.cost [Finite I] (p : Price K S) (r : Raw K S) (g : I → S)
    (hr : r.lay.supp ⊆ Set.range g) :
    p r.obj ≤ p.width g * bits r.X := by
  by_cases z : r.obj = 0
  · rw [z,p.zero]; exact mul_nonneg (p.width_nonneg g) (bits_nonneg _)
  obtain ⟨x,_⟩ := r.exists_ne z
  have : Nonempty r.X := ⟨x⟩
  rw [← p.label]
  exact p.res (r.format g hr)

/-! ### The power unit and comparison -/

def coin (K S : Type) [Field K] [Finite S] : Obj K S :=
  (Raw.label K id (Fin 2)).obj

section Compare

variable [Finite S]

lemma coin_ne : coin K S ≠ 0 := Raw.label_ne _ _ _

lemma coin_large (x : Obj K S) :
    ∀ᶠ n in atTop, ((coin K S)^n).Res x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  · exact Eventually.of_forall (fun _ => by rw [z]; exact Obj.Res.zero _)
  obtain ⟨i,_⟩ := r.exists_ne z
  have : Nonempty r.X := ⟨i⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (bits r.X))]
    with n hn
  rw [coin,Raw.label_pow]
  refine Obj.Res.trans ?_ (r.format id (by simp))
  apply Raw.label_le_bits
  simpa [bits_fun,bits_two]

lemma coin_unit : Tropical.IsPowerUnit Menu.R (Menu.single (coin K S) coin_ne) := by
  intro m
  obtain ⟨n,hn⟩ := (eventually_all.mpr (fun x : m => coin_large (x : Obj K S))).exists
  exact ⟨n,Dominated.tx (fun x hx => ⟨_,Set.pow_mem_pow (Set.mem_singleton _),hn ⟨x,hx⟩⟩)⟩

lemma AsymptoticOrder.of_prices (U V : Set (Obj K S)) (hu : U.Finite) (hu' : Live U)
    (hv : V.Finite) (hv' : Live V)
    (h : ∀ (p : Price K S) x, x ∈ U → ∃ y ∈ V, p x ≤ p y) :
    AsymptoticOrder U V :=
  Menu.compare_of_unit coin_ne coin_unit (m := ⟨U,hu,hu'⟩) (n := ⟨V,hv,hv'⟩)
    (fun p => p.pay_le_pay.mpr (h p))

end Compare

/-! ### Motion

Given separating functions that work concurrently as local
observables in the old and new layouts, ship all of them.
-/

lemma relay [Finite X] [Fintype I] [Finite Y] (t : X → K)
    (L M : Layout S X)
    (c : I → X → Y) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    ((Raw.of L t).obj * ∏ i, (Raw.edge K (a i) (b i) Y).obj).Res
      (Raw.of M t).obj := by
  let := Fintype.ofFinite X
  let E := fun i => Raw.edge K (a i) (b i) Y
  let q := (Raw.of L t).prod (Raw.pi E)
  rw [← Raw.pi_obj E, ← Raw.prod_obj, Obj.res_obj]
  change q.lay.Res q.val M t
  let f : X × X → q.X := fun p => (p.2, fun i => (c i p.1,c i p.2))
  have hf : (M.prod L).Local q.lay f := by
    intro s x y e
    refine ⟨e.2,fun i => ⟨?_,?_⟩⟩
    · rintro rfl; exact hnew i _ _ e.1
    · rintro rfl; exact hold i _ _ e.2
  have k (x y : X) : q.val (f (x,y)) = t y * (if x = y then 1 else 0) := by
    change t y * ∏ i, (if c i x = c i y then (1:K) else 0) = _
    rw [Finset.prod_boole]
    simp [show (∀ i, c i x = c i y) ↔ x = y from ⟨hsep x y,by rintro rfl; simp⟩]
  simpa [k] using Layout.res_pull_contract q.val hf ((M.prod L).pure_const 1)

namespace Price
variable (p : Price K S)

lemma relay_cost [Finite X] [Fintype I] [Finite Y] [Nonempty Y]
    (t : X → K) (L M : Layout S X)
    (c : I → X → Y) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    p (Raw.of M t).obj ≤ p (Raw.of L t).obj + (∑ i, p.d (a i) (b i)) * bits Y := by
  refine (p.res (relay t L M c a b hold hnew hsep)).trans ((p.mul_le _ _).trans ?_)
  gcongr
  exact (p.prod_le _ _).trans (by simp only [p.edge, Finset.sum_mul]; rfl)

lemma pure_cost (r : Raw K S) (h : r.lay.Pure r.val) : p r.obj = 0 :=
  le_antisymm ((p.res (Obj.Res.pure one_ne_zero h)).trans p.one.le) (p.nonneg _)

lemma colocate (x : Obj K S') (a : S) :
    p (Obj.map (fun _ => a) x) = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj]
  apply p.pure_cost
  have h : (r.lay.map (fun _ => a)).At a r.val :=
    fun _ _ e => congrArg r.val (r.lay.separate (fun i => e i rfl))
  exact h.pure

lemma width_star [Fintype I] (g : I → S) (a : S) :
    p.width g ≤ ∑ i, p.d a (g i) := by
  let r := Raw.label K g (Fin 2)
  let c (i : I) (x : I → Fin 2) := x i
  have h (i : I) : r.lay.At (g i) (c i) := fun _ _ e => e i rfl
  refine (p.relay_cost r.val (r.lay.map (fun _ => a)) r.lay c g (fun _ => a)
    (fun i => (h i).map _) h (fun _ _ e => funext e)).trans ?_
  change p (Obj.map (fun _ => a) r.obj) + _ ≤ _
  simp_rw [p.colocate, zero_add, bits_two, mul_one]
  exact le_of_eq (Finset.sum_congr rfl (fun i _ => p.d_symm _ _))

lemma move (r : Raw K S') (s : Finset S') (hs : r.lay.supp ⊆ s) (f g : S' → S) :
    p (Obj.map f r.obj) ≤ p (Obj.map g r.obj) + (∑ i ∈ s, p.d (f i) (g i)) * bits r.X := by
  by_cases z : r.obj = 0
  · rw [z,map_zero,map_zero,p.zero,zero_add]
    exact mul_nonneg (Finset.sum_nonneg (fun _ _ => p.d_nonneg ..)) (bits_nonneg _)
  obtain ⟨x,_⟩ := r.exists_ne z
  have : Nonempty r.X := ⟨x⟩
  let c (i : s) (x : r.X) := (r.lay.coord i x).out
  have h (i : s) : r.lay.At i (c i) := (r.lay.at_coord i).then_apply _
  have k (y z : r.X) (e : ∀ i, c i y = c i z) : y = z := by
    refine r.lay.separate (fun i => ?_)
    by_cases hi : i ∈ r.lay.supp
    · rw [← r.lay.coord_eq_iff]
      simpa only [c,Layout.coord_out] using congrArg (r.lay.coord i) (e ⟨i,hs hi⟩)
    exact r.lay.rel_of_notMem hi y z
  rw [← Finset.sum_attach]
  exact p.relay_cost r.val (r.lay.map g) (r.lay.map f) c (fun i => f i) (fun i => g i)
    (fun i => (h i).map g) (fun i => (h i).map f) k

lemma empty_sites [IsEmpty S] (x : Obj K S) : p x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  · rw [z,p.zero]
  obtain ⟨i,_⟩ := r.exists_ne z
  exact p.pure_cost r ((r.lay.pure_const (r.val i)).congr (fun _ =>
    congrArg r.val (r.lay.separate (by simp))))

lemma bound (D : S → S → ℝ) (x : Obj K S) :
    ∃ (M : ℝ) (s : Finset S), ∀ p : Price K S,
      (∀ a ∈ s, ∀ b ∈ s, p.d a b ≤ D a b) → p x ≤ M := by
  rcases isEmpty_or_nonempty S with e | ⟨⟨a⟩⟩
  · exact ⟨0, ∅, fun p _ => (p.empty_sites _).le⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  let s := r.lay.finite_supp.toFinset
  refine ⟨(∑ i ∈ s, D i a) * bits r.X, insert a s, fun p h => ?_⟩
  have k := p.move r s (by simp [s]) id (fun _ => a)
  rw [Obj.map_id,p.colocate,zero_add] at k
  exact k.trans (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum (fun _ hi => h _ (Finset.mem_insert_of_mem hi) _ (by simp)))
    (bits_nonneg _))

lemma compact (D : S → S → ℝ) :
    IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b} := by
  apply compact_of
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun a =>
      isClosed_iInter (fun b => isClosed_le (continuous_d a b) continuous_const))
  · intro x
    obtain ⟨_,_,h⟩ := bound D x
    exact ⟨_,fun p hp => h p (fun a _ b _ => hp a b)⟩

lemma ultralimit {A : Type*} (D : S → S → ℝ) (f : A → Price K S) (l : Ultrafilter A)
    (h : ∀ a b, ∀ᶠ i in (l : Filter A), (f i).d a b ≤ D a b) :
    ∃ p, Tendsto f (l : Filter A) (𝓝 p) := by
  have lim (x) : ∃ v, Tendsto (fun i => f i x) (l : Filter A) (𝓝 v) := by
    obtain ⟨M,s,hM⟩ := bound D x
    have ev : ∀ᶠ i in (l : Filter A), ∀ a ∈ s, ∀ b ∈ s, (f i).d a b ≤ D a b :=
      (eventually_all_finset _).mpr (fun a _ =>
        (eventually_all_finset _).mpr (fun b _ => h a b))
    obtain ⟨v,_,k⟩ := isCompact_Icc.ultrafilter_le_nhds
      (s := Set.Icc 0 M) (l.map (fun i => f i x))
      (le_principal_iff.mpr (ev.mono (fun i hi => ⟨(f i).nonneg _,hM _ hi⟩)))
    exact ⟨_,k⟩
  choose v hv using lim
  have t : Tendsto (fun i => (f i : Obj K S → ℝ)) (l : Filter A) (𝓝 v) :=
    tendsto_pi_nhds.mpr hv
  exact ⟨⟨v,closed.mem_of_tendsto t (Eventually.of_forall (fun i => (f i).spec))⟩,
    tendsto_subtype_rng.mpr t⟩

end Price

/-! ### Sharp shared-label summation -/

section Sum
variable [Finite I] [Finite X] [Fintype J] [Nonempty J]

/-  A sum is transactionally attainable, paying a shared label. -/
lemma tx_sum (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g)
    (V : Set (Obj K S)) (hl : Live V)
    (hV : ∀ j, (Raw.of L (t j)).obj * (Raw.label K g J).obj ∈ V) :
    AsymptoticOrder {(Raw.of L (∑ j, t j)).obj} V := by
  apply tx_of_exact hl
  intro ε he
  obtain ⟨n,hn,hcard⟩ :=
    ((eventually_gt_atTop 0).and (eventually_bits_types J he)).exists
  let w (f : Fin n → J) := tpi (fun i => t (f i))
  have eq (f) : (Raw.of (L.pow n) (w f)).obj = ∏ i, (Raw.of L (t (f i))).obj :=
    Raw.pi_obj (fun i => Raw.of L (t (f i)))
  refine ⟨n,hn,(Raw.of L (∑ j, t j)).power n, Raw.power_obj ..,
    J → Fin (n+1), inferInstance, inferInstance, hcard,
    fun a => ∑ f, if wordType f = a then w f else 0, ?_, ?_⟩
  · intro x
    change ∏ i, (∑ j, t j) (x i) = ∑ _, _
    rw [show (∑ j, t j) = fun y => ∑ j, t j y by ext; simp, Fintype.prod_sum]
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [w,ite_apply]
  intro a
  obtain ⟨f,hf⟩ : ∃ f : Fin n → J, ∀ b, wordType b = a → wordType f = a := by
    by_cases k : ∃ f : Fin n → J, wordType f = a
    · exact ⟨_,fun _ _ => k.choose_spec⟩
    · exact ⟨Classical.ofNonempty,fun _ q => (k ⟨_,q⟩).elim⟩
  have hs := (L.supp_pow n).trans h
  refine ⟨_,?_,Raw.select g (Raw.of (L.pow n) (w f)) hs (L.pow n) hs _ (fun b => ?_)⟩
  · rw [eq, ← Raw.label_pow]
    exact Set.mem_pow_iff_prod.mpr
      ⟨fun i => (Raw.of L (t (f i))).obj * (Raw.label K g J).obj, fun i => hV _,
        by simp [Finset.prod_mul_distrib]⟩
  · dsimp only
    split
    next hb =>
      obtain ⟨e,he⟩ := perm_of_wordType_eq ((hf b hb).trans hb.symm)
      rw [eq,eq,Fintype.prod_equiv e _ (fun i => (Raw.of L (t (b i))).obj)
        (fun i => by simp only [he])]; exact Obj.Res.refl _
    next =>
      rw [(Raw.obj_zero (r := Raw.of _ 0)).mpr rfl]
      exact Obj.Res.zero _

namespace Price
variable (p : Price K S)

lemma sum_hit (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g)
    (z : (Raw.of L (∑ j, t j)).obj ≠ 0) :
    ∃ j, (Raw.of L (t j)).obj ≠ 0 ∧
      p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J := by
  have hn : ∃ j, t j ≠ 0 := by
    by_contra! k
    exact Raw.obj_ne.mp z (show ∑ j, t j = _ from Finset.sum_eq_zero (fun _ _ => k _))
  obtain ⟨i,hi⟩ := hn
  let y (j) := (Raw.of L (t j)).obj * (Raw.label K g J).obj
  let V : Menu K S := ⟨Set.range y, Set.finite_range _,
    y i, Set.mem_range_self _, mul_ne_zero (Raw.obj_ne.mpr hi) (Raw.label_ne _ _ _)⟩
  obtain ⟨_,⟨j,rfl⟩,hz,e⟩ := p.pay_achieve V
  obtain ⟨_,hx,k⟩ := p.tx V.finite V.live
    (tx_sum L t g h _ V.live (fun _ => Set.mem_range_self _))
  rw [← p.label]
  exact ⟨j,(mul_ne_zero_iff.mp hz).1,
    k.trans ((p.le_pay hx).trans (e.le.trans (p.mul_le _ _)))⟩

lemma summation (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g) :
    ∃ j, p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J := by
  by_cases z : (Raw.of L (∑ j, t j)).obj = 0
  · rw [z,p.zero]
    exact ⟨Classical.ofNonempty, add_nonneg (p.nonneg _) (mul_nonneg (p.width_nonneg _) (bits_nonneg _))⟩
  obtain ⟨_,_,b⟩ := p.sum_hit L t g h z
  exact ⟨_,b⟩

lemma ρ_sum (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g) :
    ∃ j, p.ρ (Raw.of L (∑ j, t j)).obj ≤
      p.ρ (Raw.of L (t j)).obj * 2 ^ (p.width g * bits J) := by
  by_cases z : (Raw.of L (∑ j, t j)).obj = 0
  · rw [z,p.ρ_zero]
    exact ⟨Classical.ofNonempty,mul_nonneg (p.nonneg_ρ _) (by positivity)⟩
  obtain ⟨j,hj,k⟩ := p.sum_hit L t g h z
  refine ⟨j,?_⟩
  rw [p.ρ_of z,p.ρ_of hj,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) k

end Price

end Sum

/-  Compatibility with earlier flat profiles, in the complex plane case. -/
lemma profile (p : Price ℂ Plane) :
    ∃ v : Flat.Profile, ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) t,
      v.ρ L t = p.ρ (Raw.of L t).obj := by
  let r {X} (L : Layout Plane X) t :=
    if _ : Finite X then p.ρ (Raw.of L t).obj else 0
  have eq {X} [Finite X] (L : Layout Plane X) t : r L t = p.ρ (Raw.of L t).obj :=
    dite_eq_left (by assumption)
  let v : Flat.Profile := {
    ρ := r
    nonneg := by intros; rw [eq]; exact p.nonneg_ρ _
    zero := by intros; rw [eq,Raw.obj_zero.mpr, p.ρ_zero]; rfl
    mono := by intros; rw [eq,eq]; apply p.ρ_res; exact Obj.res_obj.mpr (by assumption)
    prod := by
      intro J _ X _ _ L t
      simp only [eq, ← p.ρ_prod]
      exact congrArg p.ρ (Raw.pi_obj (fun i => Raw.of (L i) (t i)))
    weak := by
      intro s
      let g (i : s) := (i : Plane)
      refine ⟨_,p.width_nonneg g,?_⟩
      intro X _ _ L h J _ _ t
      simp only [eq]
      exact p.ρ_sum L t g (fun _ hx => ⟨⟨_,h hx⟩,rfl⟩)
  }
  exact ⟨v,fun _ _ => eq ..⟩

/-! ### Wire laws in the complex case -/
open WireGeometry

def Price.logPrice [Finite S] (p : Price ℂ S) : LogPrice S where
  val L T := p (Raw.of L T).obj
  d := p.d
  penalty := p.width id
  penalty_nonneg := p.width_nonneg _
  restriction _ h := p.res (Obj.res_obj.mpr h)
  prod L M T U h k := p.mul (x := (Raw.of L T).obj) (y := (Raw.of M U).obj) (Raw.obj_ne.mpr h) (Raw.obj_ne.mpr k)
  pow L T _ n := by
    change p ((Raw.of L T).power n).obj = _
    rw [Raw.power_obj,p.pow]
  wire _ _ _ _ _ := p.edge _ _
  add {X} _ L {T U} _ _ _ := by
    obtain ⟨j,b⟩ := p.summation L (fun b : Bool => if b then T else U) id (by simp)
    simp only [bits_bool,mul_one,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] at b
    apply b.trans
    split
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _

lemma Price.complex_laws [PriceGeometry] (p : Price ℂ S) : WireLaws p.d := by
  have h {J : Type} [Finite J] [Nonempty J] (f : J → S) : WireLaws (Distance.pull p.d f) := by
    rw [show Distance.pull p.d f = (p.pull f).d from funext
      (fun _ => funext (fun _ => (p.d_pull ..).symm))]
    exact PriceGeometry.laws (p.pull f).logPrice
  -- As WireGeometry.Local.laws
  exact {
    self := fun x => (h ![x]).self 0
    comm := p.d_symm
    triangle := fun x y z => (h ![x,y,z]).triangle 0 1 2
    convex := fun a b z a' b' z' => (h ![a,b,z,a',b',z']).convex 0 1 2 3 4 5
    crossing := fun x y z w t u δ ht hu hl hr a a' m m' =>
      (h ![x,y,z,w,a,a',m,m']).crossing 0 1 2 3 t u δ ht hu hl hr 4 5 6 7
  }

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask
section

/-!
# TensorPrice: masking and field change.

In packet ticketing, the primitive restriction kernels
may be required to be masks (0/1). Thus field compatible.
Use to extend prices to complex tensors.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {Y : Type}

/-  Mask restriction, given by a pure integer 0/1 kernel. -/
def Mask (r s : Raw K S) : Prop :=
  ∃ k : r.X × s.X → ℤ, (r.lay.prod s.lay).Pure k ∧
    (∀ p, k p = 0 ∨ k p = 1) ∧
    ∀ j, s.val j = ∑ᶠ i, r.val i * (k (i,j) : K)

lemma Mask.res {r s : Raw K S} (h : Mask r s) : r.obj.Res s.obj :=
  let ⟨_,hk,_,e⟩ := h
  Obj.res_obj.mpr ⟨_,hk.hom (Int.castRingHom K),e⟩

lemma mask_basis (r : Raw K S) (hz : r.obj ≠ 0) [Finite X] (L : Layout S X) (i : X) :
    ∃ d : K, d ≠ 0 ∧ Mask r (Raw.of L (fun j => if j = i then d else 0)) := by
  let := Fintype.ofFinite r.X
  obtain ⟨x,z⟩ := r.exists_ne hz
  refine ⟨r.val x,z,_,Layout.pure_eq (r.lay.prod L).local_id
    ((r.lay.prod L).local_const _ (x,i)),?_,?_⟩
  · intro; split <;> simp
  · intro j
    change (if j = i then _ else _) = _
    simp [finsum_eq_sum_of_fintype, ite_and]

/-  An alphabet that contains enough mask outputs.
For each primitive input word, choose a representative
such that masks on its powers contribute packets. -/
def Receives (A : Alpha K S) (V : Set (Obj K S)) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ x ∈ V^m, ∃ r : Raw K S, r.obj = x ∧
    ∀ (n : ℕ), 0 < n → ∀ s : Raw K S, Mask (r.power n) s → (m*n,s.obj) ∈ A

section
variable {A : Alpha K S} {V : Set (Obj K S)}

lemma Receives.complete (h : Receives A V) (hl : Live V) : Complete A := by
  apply complete_of_basis
  intro m hm X _ L i
  obtain ⟨x,hx,z⟩ := hl.pow m
  obtain ⟨r,rfl,hr⟩ := h m hm x hx
  obtain ⟨d,hd,k⟩ := mask_basis (r.power 1) (by rwa [Raw.power_obj,pow_one]) L i
  exact ⟨d,hd,by simpa using hr _ Nat.one_pos _ k⟩

variable [Finite S]

lemma rate_mask (hc : Complete A) {m : ℕ} (hm : 0 < m)
    (r s : Raw K S) (h : r.obj.Res s.obj)
    (g : ∀ n : ℕ, 0 < n → ∀ z : Raw K S, Mask (r.power n) z → (m*n,z.obj) ∈ A) :
    Rate A m s.obj 0 := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨k,hk,e⟩ := (Layout.res_iff ..).mp (Obj.res_obj.mp h)
  apply rate_of_exact hc hm
  intro ε he
  obtain ⟨n,hn,np⟩ := ((eventually_gt_atTop 0).and
    (eventually_poly_le (Fintype.card (r.X × s.X))
      (show 0 < ε*m by positivity))).exists
  obtain ⟨B,_,hB,c,k',sync,pure,zeroone⟩ := TensorHeight.mask_pow hk n
  let mask (b : B) (z : (Fin n → r.X) × (Fin n → s.X)) :=
    k' b (fun i => (z.1 i,z.2 i))
  have sync' (x : Fin n → r.X) (y : Fin n → s.X) :
      ∏ i, k (x i,y i) = ∑ b, c b * mask b (x,y) :=
    sync (fun i => (x i,y i))
  let t b y := ∑ x, tpow r.val n x * (mask b (x,y) : K)
  have sum (y) : tpow s.val n y = ∑ b, c b * t b y := by
    simp_rw [tpow_apply,e,Fintype.prod_sum, Finset.prod_mul_distrib, sync', Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [t, Finset.mul_sum,mul_left_comm]
  have masks (b) : Mask (r.power n) (Raw.of (s.lay.pow n) (t b)) := by
    refine ⟨mask b,(pure b).pull (fun _ _ _ h i => ⟨h.1 i,h.2 i⟩),fun _ => zeroone b _,?_⟩
    intro y
    rw [finsum_eq_sum_of_fintype]
  refine ⟨n,hn,?_⟩
  rw [← Raw.power_obj]
  refine (Single.of_sum (s.lay.pow n) _ t c sum
    (fun b => Single.atom (g n hn _ (masks b)) (by positivity))).mono Set.Subset.rfl ?_
  rw [add_zero,Nat.cast_mul,← mul_assoc]
  rcases isEmpty_or_nonempty B with _|_
  · rw [bits_subsingleton]; positivity
  · rw [bits_le_iff]
    exact le_trans (by exact_mod_cast hB) np

/-  Mask normal form. -/
lemma AsymptoticSpan.mask {x : Obj K S} (buy : AsymptoticSpan x V) (hl : Live V) (h : Receives A V) :
    Rate A 1 x 0 := by
  have hc := h.complete hl
  refine (buy_iff.mp buy).substitute hc Nat.one_pos ?_
  rintro m z ⟨y,hy,k⟩ hm
  obtain ⟨r,rfl,g⟩ := h m hm y hy
  obtain ⟨s,rfl⟩ := z.exists_rep
  exact rate_mask hc hm _ _ k g

end

/-! ### Base change

Any embedding; the application only needs embedding into
complex numbers.
-/
variable {F : Type} [Field F] (σ : K →+* F)

lemma Raw.unbase [Finite X] (L : Layout S X) (t : X → F)
    (x : Obj K S) (h : (of L t).obj = Obj.base σ x) :
    ∃ u : X → K, (of L u).obj = x ∧ ∀ i, σ (u i) = t i := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← base_obj] at h
  rcases obj_eq.mp h with ⟨e,he,k⟩ | ⟨z,k⟩
  · exact ⟨fun i => r.val (e i),obj_eq.mpr (.inl ⟨e,he,fun _ => rfl⟩),fun i => (k i).symm⟩
  · refine ⟨0,(obj_zero.mpr rfl).trans ((base_obj_zero σ).mp (obj_zero.mpr k)).symm,?_⟩
    change t = 0 at z
    simp [z]

lemma ShortEntry.base {c : ℝ} {x : K} (h : ShortEntry c x) : ShortEntry c (σ x) := by
  intro hf
  obtain ⟨hx,g⟩ := h (NumberField.of_ringEquiv _ _ σ.rangeRestrictFieldEquiv.symm)
  exact ⟨hx.map σ.toIntAlgHom,fun τ => g (τ.comp σ)⟩

lemma DualBound.unbase {A : Set (Obj K S)} {B : Set (Obj F S)}
    {c b : ℝ} {x : Obj K S}
    (t : DualBound B c b (Obj.base σ x)) (g : B ⊆ Obj.base σ '' A) :
    DualBound A c b x := by
  rintro X _ L v rfl
  obtain ⟨W,n,m,h⟩ := t _ L (fun i => σ (v i)) rfl
  have lift (w) (hw : w ∈ W) : ∃ u : X → K, (Raw.of L u).obj ∈ A ∧ ∀ i, σ (u i) = w i := by
    obtain ⟨y,hy,e⟩ := g (m w hw)
    obtain ⟨u,rfl,k⟩ := Raw.unbase σ L w y e.symm
    exact ⟨_,hy,k⟩
  choose! u hu e using lift
  refine Tests.of_family W u n hu (fun f hf k => σ.injective ?_)
  rw [map_zero,map_sum]
  simp_rw [map_mul]
  refine h (fun i => σ (f i)) (fun i => (hf i).base _) (fun w hw => ?_)
  simpa [map_sum,e w hw] using congrArg σ (k w hw)

lemma Mask.unbase (r : Raw K S) (s : Raw F S) (h : Mask (r.base σ) s) :
    ∃ x : Obj K S, r.obj.Res x ∧ Obj.base σ x = s.obj := by
  let := Fintype.ofFinite r.X
  obtain ⟨k,hk,d,e⟩ := h
  let t (j : s.X) := ∑ i, r.val i * (k (i,j) : K)
  have m : Mask r (Raw.of s.lay t) :=
    ⟨k,hk,d,fun _ => by rw [finsum_eq_sum_of_fintype]⟩
  have eq : (fun j => σ (t j)) = s.val := by
    funext j
    rw [e,finsum_eq_sum_of_fintype]
    simp only [t,map_sum,map_mul,map_intCast]
  exact ⟨_,m.res,congrArg (fun v => (Raw.of s.lay v).obj) eq⟩

lemma Raw.base_power (r : Raw K S) (n : ℕ) :
    (r.power n).base σ = (r.base σ).power n :=
  congrArg (Raw.of (r.lay.pow n)) (funext (fun x => mask_map_finset_prod σ (fun i => r.val (x i)) Finset.univ))

variable {V : Set (Obj K S)}

def basePkt (p : ℕ × Obj K S) : ℕ × Obj F S := (p.1,Obj.base σ p.2)

lemma receives_base :
    Receives (basePkt σ '' Packets V) (Obj.base σ '' V) := by
  intro m _ x hx
  rw [← Set.image_pow] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨r,rfl⟩ := y.exists_rep
  refine ⟨r.base σ, rfl, fun n _ s h => ?_⟩
  rw [← Raw.base_power] at h
  obtain ⟨z,hz,e⟩ := h.unbase σ _ _
  refine ⟨(m*n,z),⟨_,?_,hz⟩,Prod.ext rfl e⟩
  change _ ∈ V^(m*n)
  rw [pow_mul,Raw.power_obj]
  exact Set.pow_mem_pow hy

lemma words_base {A : Alpha K S} {B : Alpha F S} (h : B ⊆ basePkt σ '' A)
    (n : ℕ) :
    Words B n ⊆ Obj.base σ '' Words A n := by
  rintro _ ⟨I,_,l,w,hl,hw,rfl,rfl⟩
  have e (i) : ∃ x, (l i,x) ∈ A ∧ Obj.base σ x = w i := by
    obtain ⟨⟨m,x⟩,hx,k⟩ := h (hw i)
    change (m,_) = _ at k
    obtain ⟨rfl,g⟩ := Prod.mk.inj k
    exact ⟨_,hx,g⟩
  choose x hx g using e
  exact ⟨_,⟨_,inferInstance,_,_,hl,hx,rfl,rfl⟩,by rw [map_prod]; simp [g]⟩

lemma Live.base (h : Live V) : Live (Obj.base σ '' V) :=
  let ⟨_,hx,z⟩ := h
  ⟨_,⟨_,hx,rfl⟩,by simpa using z⟩

lemma AsymptoticSpan.unbase [Finite S] {x : Obj K S}
    (buy : AsymptoticSpan (Obj.base σ x) (Obj.base σ '' V)) (hl : Live V) :
    AsymptoticSpan x V := by
  rw [buy_iff]
  intro c hc ε he
  obtain ⟨D,hD,h,t⟩ := buy.mask (hl.base σ) (receives_base σ) c hc ε he
  have := hD.fintype
  choose a ha e using fun d : D => h d.2
  refine ⟨Set.range a, Set.finite_range _,Set.range_subset_iff.mpr ha,?_⟩
  filter_upwards [t] with n tn
  rw [← map_pow] at tn
  exact tn.unbase σ (words_base σ (fun d hd => ⟨_,Set.mem_range_self ⟨d,hd⟩,e _⟩) _)

/-  Reflect transactions. -/
lemma AsymptoticOrder.unbase {U : Set (Obj K S)}
    (t : AsymptoticOrder (Obj.base σ '' U) (Obj.base σ '' V)) (hl : Live V) :
    AsymptoticOrder U V := by
  intro T _ _ f m x hx s z k
  by_cases z0 : z = 0
  · rw [z0]; exact AsymptoticSpan.zero _
  have sl := Live.singleton ((mul_ne_zero_iff.mp (k.ne z0)).1)
  refine AsymptoticSpan.unbase σ ?_ (sl.mul ((hl.map f).pow _))
  have eq (W : Set (Obj K S)) :
      (Obj.map f '' (Obj.base σ '' W))^m =
      Obj.base σ '' (Obj.map f '' W)^m := by
    rw [Set.image_pow,Set.image_image,Set.image_image]
    simp_rw [Obj.map_base]
  rw [Set.image_mul,Set.image_singleton,← eq]
  refine t _ f m (Obj.base σ x) (by rw [eq]; exact ⟨_,hx,rfl⟩) _ _ ?_
  rw [← map_mul]
  exact k.base σ

def Menu.base : Menu K S →* Menu F S where
  toFun m := ⟨_,m.finite.image _,m.live.base σ⟩
  map_one' := SetLike.coe_injective (by
    change _ '' (1 : Set (Obj K S)) = 1
    rw [Set.image_one,map_one]
    rfl)
  map_mul' _ _ := SetLike.coe_injective (Set.image_mul _)

lemma Menu.base_single {x : Obj K S} (hx : x ≠ 0) :
    base σ (single x hx) = single (Obj.base σ x) (by simpa using hx) :=
  SetLike.coe_injective Set.image_singleton

lemma Raw.base_label [Finite I] (g : I → S) [Finite X] :
    (label K g X).base σ = label F g X := by
  refine congrArg (of (Layout.shared g X)) (funext (fun x => ?_))
  change σ (shared _ _ _ x) = shared _ _ _ x
  unfold shared
  split <;> simp

lemma Raw.base_edge (a b : S) [Finite X] :
    (edge K a b X).base σ = edge F a b X := by
  refine congrArg (of (Layout.wire a b X)) (funext (fun x => ?_))
  change σ (wire _ _ x) = wire _ _ x
  unfold wire
  split <;> simp

lemma Menu.base_coin [Finite S] :
    base σ (single (coin K S) coin_ne) = single (coin F S) coin_ne := by
  apply SetLike.coe_injective
  rw [base_single]
  simp only [coe_single,coin,← Raw.base_obj,Raw.base_label]

lemma extend_finite [Finite S] (p : Price K S) :
    ∃ q : Price F S, ∀ x, q (Obj.base σ x) = p x := by
  obtain ⟨v,hv,h⟩ := Menu.compatible.extend_image p.tropical (Menu.base σ)
    (fun _ _ => SetLike.coe_injective (Set.image_union ..))
    (fun _ m t => AsymptoticOrder.unbase σ t m.live) (by rw [Menu.base_coin]; exact coin_unit)
  obtain ⟨q,rfl⟩ := Price.of_tropical hv
  refine ⟨q,fun x => ?_⟩
  by_cases z : x = 0
  · simp [z]
  simpa [Menu.base_single] using h (Menu.single x z)

/-  Realize distances and auxiliary closed constraints, by
realizing on finite supports. -/
lemma glue [Nonempty S] (D : S → S → ℝ)
    (C : Finset S → Set (Price K S)) (hc : ∀ s, IsClosed (C s))
    (hm : Antitone C)
    (he : ∀ s : Finset S, [Nonempty s] → ∃ p ∈ C s, ∀ a ∈ s, ∀ b ∈ s, p.d a b = D a b) :
    ∃ p : Price K S, p.d = D ∧ ∀ s, p ∈ C s := by
  have h (s) : ∃ p ∈ C s, ∀ a ∈ s, ∀ b ∈ s, p.d a b = D a b := by
    let s' := insert (Classical.arbitrary S) s
    have : Nonempty s' := ⟨_,Finset.mem_insert_self _ _⟩
    have le : s ≤ s' := Finset.subset_insert _ _
    obtain ⟨p,hp,g⟩ := he s'
    exact ⟨_,hm le hp,fun _ ha _ hb => g _ (le ha) _ (le hb)⟩
  choose f hf hd using h
  obtain ⟨l,hl⟩ := Ultrafilter.exists_le (atTop : Filter (Finset S))
  have ev (a b) : ∀ᶠ s in (l : Filter (Finset S)), (f s).d a b = D a b :=
    ((eventually_ge_atTop ({a,b} : Finset S)).filter_mono hl).mono (fun s hs =>
      hd s a (hs (by simp)) b (hs (by simp)))
  obtain ⟨p,hp⟩ := Price.ultralimit D f l (fun a b => (ev a b).mono (fun _ e => e.le))
  exact ⟨p, funext (fun a => funext (fun b =>
    (isClosed_eq (Price.continuous_d a b) continuous_const).mem_of_tendsto hp (ev a b))),
    fun s => (hc s).mem_of_tendsto hp
      (((eventually_ge_atTop s).filter_mono hl).mono (fun t h => hm h (hf t)))⟩

lemma extended_d (p : Price K S) (q : Price F S)
    (h : ∀ x, q (Obj.base σ x) = p x) :
    q.d = p.d := by
  funext a b
  rw [Price.d,Price.d,← h,← Raw.base_obj,Raw.base_edge]

lemma extend_field (p : Price K S) :
    ∃ q : Price F S, ∀ x, q (Obj.base σ x) = p x := by
  rcases isEmpty_or_nonempty S with _|_
  · exact extend_finite σ p
  let C (s : Finset S) : Set (Price F S) :=
    {q | ∀ x : Obj K S, x.supp ⊆ s → q (Obj.base σ x) = p x}
  have closed (s) : IsClosed (C s) := by
    simp only [C,Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
      isClosed_eq (Price.continuous_eval _) continuous_const))
  have mono : Antitone C := fun _ _ h _ hq x hx => hq x (hx.trans h)
  obtain ⟨q,_,hq⟩ := glue p.d C closed mono (by
    intro s _
    let i : s → S := Subtype.val
    obtain ⟨v,hv⟩ := extend_finite σ (p.pull i)
    let f (a : S) : s := if h : a ∈ s then ⟨a,h⟩ else Classical.ofNonempty
    have eq : Set.EqOn (i ∘ f) id s := fun _ ha => by simp [i,f,Finset.mem_coe.mp ha]
    refine ⟨v.pull f, ?_, fun a ha b hb => ?_⟩
    · intro x hx
      rw [Price.pull_apply, Obj.map_base, hv, Price.pull_apply, Obj.map_map,
        Obj.map_congr (eq.mono hx), Obj.map_id]
    · rw [Price.d_pull, extended_d σ _ _ hv, Price.d_pull]
      exact congrArg₂ p.d (eq ha) (eq hb))
  exact ⟨q,fun x => hq x.finite_supp.toFinset x (by simp)⟩

/-  Transfer complex wire rigidity back to the arithmetic field. -/
lemma wirelaws [WireGeometry.PriceGeometry] (f : K →+* ℂ) (p : Price K S) :
    WireGeometry.WireLaws p.d := by
  obtain ⟨q,hq⟩ := extend_field f p
  rw [← extended_d f p q hq]
  exact q.complex_laws

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

end
end
end
end

-- From the 4.36.0 mathematical port, Part105Square.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer
section

/-! # Transference interface for dual approximation arguments

Classical geometry of numbers: inhomogeneous approximation in terms of dual
obstructions. Polynomial losses suffice here. We use this to transport
information through algebraic approximations in the tensor arguments.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Module Matrix
open scoped InnerProductSpace

/-  The subring of Gaussian integers in the complex numbers. -/
def gaussian : Subring ℂ := GaussianInt.toComplex.range

theorem mem_gaussian {z : ℂ} :
    z ∈ gaussian ↔ ∃ a b : ℤ, z = a + b * Complex.I := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_, _, GaussianInt.toComplex_def w⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨⟨a,b⟩, GaussianInt.toComplex_def' ..⟩

theorem I_mem_gaussian : Complex.I ∈ gaussian :=
  mem_gaussian.mpr ⟨0, 1, by simp⟩

/-  Transference principles (assembly node). -/
class TransferLaws : Prop where
  /-  Inhomogeneous approximation in Euclidean space. -/
  euclidean {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (Γ : Submodule ℤ E) (x : E) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : E, ‖y‖ ≤ H →
        (∀ z ∈ Γ, ∃ n : ℤ, ⟪y,z⟫_ℝ = n) → ∃ n : ℤ, |⟪y,x⟫_ℝ - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (finrank ℝ E : ℝ)^2 / H
  /-  Coordinate formulation (sup norm). -/
  real {ι : Type} [Fintype ι]
      (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : ι → ℝ, (∀ i, |y i| ≤ H) →
        (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → ∃ n : ℤ, |y ⬝ᵥ x - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H
  /-  Complex torus approximation by a dictionary (dual obstruction only). -/
  torus {ι κ : Type} [Fintype ι] [Fintype κ]
      (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
      (hy : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
        (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        (∀ j, B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        p ⬝ᵥ y = 0) :
      ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧
        ∀ i, ∃ g ∈ gaussian, ‖y i - (X *ᵥ z) i - g‖ ≤ ε

end OAI.NumberTheory.Transcendence.Arith

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Extension
section

/-!
# TensorPrice: stretching sites, price extension.

We can insert sites and bound the extended price by the
average cost for two ways of moving the sites back.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

lemma AsymptoticSpan.unmap {x : Obj K S} {i : S → S'} {f : S' → S}
    {Y : Set (Obj K S')} {Z : Set (Obj K S)}
    (h : AsymptoticSpan (Obj.map i x) Y) (hi : Function.LeftInverse f i)
    (g : (Packets Y).pre i ⊆ Packets Z) :
    AsymptoticSpan x Z := by
  intro c ε he
  obtain ⟨A,hf,ha,t⟩ := h c ε he
  refine ⟨A.pre i, Alpha.finite_pre hf hi, fun p hp => g (ha hp), ?_⟩
  filter_upwards [t] with n tn
  rw [← map_pow] at tn
  exact tn.word_unmap hi

/-  Pull a transaction back to the original sites.
The retraction on the supply may depend on the supply word. -/
lemma AsymptoticOrder.retract {i : S → S'}
    {A Z : Set (Obj K S)} {Y : Set (Obj K S')}
    (h : AsymptoticOrder (Obj.map i '' A) Y)
    [Finite I] [Nonempty I] (f : I → S' → S)
    (hf : ∀ j, Function.LeftInverse (f j) i)
    (g : ∀ (m : ℕ) y, y ∈ Y^m → ∃ j, Obj.map (f j) y ∈ Z^m) :
    AsymptoticOrder A Z := by
  intro T _ _ r m x hx s z hr
  let d : T → I → T := fun a _ => a
  let e : I → (I → T) → T := fun j u => u j
  have hed (j) : Function.LeftInverse (e j) d := fun _ => rfl
  let b : S' → I → T := fun s j => r (f j s)
  have hx' : Obj.map d x ∈ (Obj.map b '' (Obj.map i '' A)) ^ m := by
    rw [← Set.image_pow] at hx
    rw [← Set.image_pow, ← Set.image_pow]
    obtain ⟨x,hx,rfl⟩ := hx
    refine ⟨_, ⟨x,hx,rfl⟩,?_⟩
    rw [Obj.map_map,Obj.map_map,
      show b ∘ i = d ∘ r from funext (fun _ => funext (fun j => congrArg r (hf j _)))]
  have hr' := hr.map d
  rw [map_mul] at hr'
  refine (h _ b m _ hx' _ _ hr').unmap (hed Classical.ofNonempty) ?_
  rintro ⟨n,u⟩ ⟨w,hw,k⟩
  change w.Res (Obj.map d u) at k
  rw [mul_pow, Set.singleton_pow, ← pow_mul, ← Set.image_pow] at hw
  obtain ⟨_,rfl,_,⟨y,hy,rfl⟩,rfl⟩ := hw
  obtain ⟨j,hj⟩ := g _ _ hy
  have mvd : Obj.map (e j) (Obj.map b y) = Obj.map r (Obj.map (f j) y) := by
    rw [Obj.map_map,Obj.map_map]
    rfl
  have k' := k.map (e j)
  rw [map_mul,map_pow,mvd,Obj.leftInverse_map (hed j),Obj.leftInverse_map (hed j)] at k'
  refine ⟨_,?_,k'⟩
  rw [mul_pow,Set.singleton_pow, ← pow_mul, ← Set.image_pow]
  exact Set.mul_mem_mul rfl ⟨_,hj,rfl⟩

/-  Round-robin balancing. -/
lemma balance {k m : ℕ} (hk : 0 < k) (w : Fin (k*m) → ℝ) (b M : ℝ)
    (hw : ∀ i, w i ∈ Set.Icc 0 M)
    (h : ∑ i, w i ≤ m*b) :
    ∃ e : Fin m × Fin k ≃ Fin (k*m), ∀ i, ∑ j, w (e (i,j)) ≤ b + M := by
  obtain _|k := k
  · cases hk
  let e := (Equiv.prodComm (Fin m) (Fin (k+1))).trans
    (finProdFinEquiv.trans (Tuple.sort w))
  refine ⟨e,fun i => ?_⟩
  have dif (i') : ∑ j, w (e (i,j)) ≤ ∑ j, w (e (i',j)) + M := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun j => w (e (i',j)))]
    refine add_le_add ((Finset.sum_le_sum (fun j _ => ?_)).trans
      (le_add_of_nonneg_left (hw _).1)) (hw _).2
    refine Tuple.monotone_sort w (a := finProdFinEquiv (j.castSucc,i))
      (b := finProdFinEquiv (j.succ,i')) ?_
    change i.val + m*j.val ≤ i'.val + m*(j.val + 1)
    rw [Nat.mul_add,Nat.mul_one];omega
  have sum : ∑ i', ∑ j, w (e (i',j)) = ∑ a, w a :=
    (Fintype.sum_prod_type (fun p => w (e p))).symm.trans (e.sum_comp _)
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [← mul_le_mul_iff_right₀ hm,mul_add]
  have d := Finset.sum_le_sum (s := Finset.univ) (fun i' _ => dif i')
  simp only [Finset.sum_add_distrib, sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at d
  exact d.trans (add_le_add h le_rfl)

section

variable [Fintype I] [Nonempty I] (p : Price K S)
  (i : S → S') (f : I → S' → S)
  (hf : ∀ j, Function.LeftInverse (f j) i)
  (t : I → ℝ) (ht : ∀ j, 0 ≤ t j) (hone : ∑ j, t j = 1)

include ht hone in
lemma some_le_average (c : I → ℝ) :
    ∃ j, c j ≤ ∑ l, t l * c l := by
  obtain ⟨j,hj⟩ := Finite.exists_min c
  exact ⟨j, calc
    c j = ∑ l, t l * c j := by rw [← Finset.sum_mul,hone,one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_left (hj _) (ht _))⟩

include hf ht hone

/-  Core consistency proof. -/
lemma stretch_bound (A : Menu K S) (Y : Menu K S') (b : ℝ)
    (hb : ∀ y ∈ Y, ∑ j, t j * p (Obj.map (f j) y) ≤ b)
    (h : Menu.R (Menu.map i A) Y) :
    p.pay A ≤ b := by
  -- Pool W of retracted options
  let W := Finset.univ.sup' Finset.univ_nonempty (fun j => Menu.map (f j) Y)
  have mem (j) (y) (hy : y ∈ Y) : Obj.map (f j) y ∈ W :=
    (Menu.mem_sup' _).mpr ⟨j,Finset.mem_univ _,Menu.mem_map.mpr ⟨y,hy,rfl⟩⟩
  let M := p.pay W
  apply Tropical.le_of_amortized M
  intro k hk
  -- Z = cheap k-bundles
  let Z : Menu K S := ⟨{x | x ∈ W^k ∧ p x ≤ k*b+M}, ((W^k).finite).subset
    (fun _ hx => hx.1), by
      obtain ⟨y,hy,z⟩ := Y.live
      obtain ⟨j,hj⟩ := some_le_average t ht hone (fun j => p (Obj.map (f j) y))
      refine ⟨_, ⟨Menu.pow_mem (mem j y hy) k,?_⟩, pow_ne_zero k (by simpa using z)⟩
      rw [p.pow]
      exact (mul_le_mul_of_nonneg_left (hj.trans (hb y hy)) (by positivity)).trans
        (le_add_of_nonneg_right (p.pay_nonneg _))⟩
  rw [← p.pay_pow]
  suffices H : Menu.R (A^k) Z from
    (p.pay_tx H).trans (p.pay_le.mpr (fun _ hx => hx.2))
  have hk' : Menu.R (Menu.map i (A^k)) (Y^k) := by
    rw [map_pow]
    exact AsymptoticOrder.pow h _
  refine AsymptoticOrder.retract hk' f hf ?_
  intro m y hy
  rw [Menu.coe_pow, ← pow_mul] at hy
  obtain ⟨w,hw,rfl⟩ := Set.mem_pow_iff_prod.mp hy
  obtain ⟨j,hj⟩ := some_le_average t ht hone (fun j => ∑ l, p (Obj.map (f j) (w l)))
  simp_rw [Finset.mul_sum] at hj
  -- transpose averages, infer one cheap retraction for this word
  rw [Finset.sum_comm] at hj
  let x := fun l => Obj.map (f j) (w l)
  have hx (l) : x l ∈ W := mem _ _ (hw l)
  have tot : ∑ l, p (x l) ≤ m*(k*b) := by
    calc
      _ ≤ ∑ _l : Fin (k*m), b := hj.trans (Finset.sum_le_sum (fun _ _ => hb _ (hw _)))
      _ = _ := by simp; ring
  obtain ⟨e,he⟩ := balance hk (fun l => p (x l)) _ M
    (fun l => ⟨p.nonneg _,p.le_pay (hx l)⟩) tot
  -- split into cheap k-bundles
  refine ⟨j,Set.mem_pow_iff_prod.mpr ⟨fun u => ∏ l, x (e (u,l)), fun u =>
    ⟨Set.mem_pow_iff_prod.mpr ⟨_,fun _ => hx _,rfl⟩,
      (p.prod_le _ _).trans (he u)⟩,?_⟩⟩
  rw [map_prod]
  exact (Fintype.prod_prod_type (fun a => x (e a))).symm.trans (e.prod_comp _)

lemma stretch_finite [Finite S'] :
    ∃ q : Price K S', q.pull i = p ∧
      ∀ x, q x ≤ ∑ j, t j * p (Obj.map (f j) x) := by
  let r x := ∑ j, t j * p (Obj.map (f j) x)
  let L (m : Menu K S') b := ∃ A, Menu.map i A = m ∧ p.pay A = b
  let U (m : Menu K S') b := ∀ x ∈ m, r x ≤ b
  have c : Tropical.Constraints L U := {
    one := ⟨1,map_one _,p.pay_one⟩
    upper := by
      rintro _ _ ⟨A,rfl,rfl⟩ _ ⟨x,hx,rfl⟩
      have e (j) := Obj.leftInverse_map (hf j) x
      simp only [r,e,← Finset.sum_mul,hone,one_mul]
      exact p.le_pay hx
    mul := by
      rintro _ _ _ _ ⟨A,rfl,rfl⟩ ⟨B,rfl,rfl⟩
      exact ⟨_,map_mul _ _ _,p.pay_mul _ _⟩
    mul_upper := by
      rintro m n a b ha hb _ ⟨x,hx,y,hy,rfl⟩
      refine le_trans ?_ (add_le_add (ha x hx) (hb y hy))
      unfold r
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [map_mul,← mul_add]
      exact mul_le_mul_of_nonneg_left (p.mul_le _ _) (ht j)
    sup := by
      rintro _ _ _ _ ha hb x (h|h)
      · exact le_max_of_le_left (ha x h)
      · exact le_max_of_le_right (hb x h)
  }
  have up {x} (h : x ≠ 0) : U (Menu.single x h) (r x) := fun _ hy => (congrArg r hy).le
  obtain ⟨v,hv,he,hb⟩ := Menu.compatible.extend coin_unit (up coin_ne) c (by
    rintro _ Y _ b ⟨A,rfl,rfl⟩
    exact stretch_bound p i f hf t ht hone A Y b)
  obtain ⟨q,rfl⟩ := Price.of_tropical hv
  refine ⟨q,Price.ext_pay (fun A => (q.pay_pull i A).trans (he _ _ ⟨_,rfl,rfl⟩)),
    fun x => ?_⟩
  by_cases z : x = 0
  · simp [z]
  rw [← q.pay_single z]
  exact hb _ _ (up z)

end

lemma stretch [Finite S'] (p : Price K S) (i : S → S') (f g : S' → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K S', q.pull i = p ∧
      ∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x) := by
  simpa [Fintype.sum_bool] using stretch_finite p i (fun b : Bool => cond b f g)
    (by rintro (_|_); exact hg; exact hf) (fun b => cond b (1-t) t)
    (by rintro (_|_); exact ht.1; exact sub_nonneg.mpr ht.2) (by simp)

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Basic
section

/-! # Common field -/

namespace OAI.NumberTheory.Transcendence

/-  The algebraic numbers, inside ℂ. Use `↥qbar` or just `qbar` as type. -/
noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ

-- Bridge for instance synthesis with the default ℚ-algebra instance (diamond
-- with the IntermediateField instance; defeq at default transparency).
instance : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
instance : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ

end OAI.NumberTheory.Transcendence

end

-- OAI.NumberTheory.Transcendence.Tensor.Dual.Separation
section

/-!
# The mesh separator

Start in an integral coordinate format with a target `Y` and complex
subspace `S`. If `Y` cannot be approximated by integer points of `S`
divided by `D`, modulo a large `Q`, then a short integral separator
`f` exists. This is inhomogeneous lattice transference. In addition, `f`
vanishes on algebraic-integer points of small house whose conjugates
lie in `S`. Indeed `f` evaluates there to an algebraic integer divisible
by `DQ`, and we control the absolute value in all conjugates.

In the restricted variant, targetting a real point, the Q-obstruction is
only needed *inside* a second subspace T containing S. The short real probe
agrees with an integral probe on T's integral points. To see this one
extends a functional on a saturated sublattice. Vanishing still works:
on each conjugate of the atom, the real probe agrees with the integral one.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual

variable {I : Type} [Fintype I]

section Arithmetic
open NumberField
variable {K : Type} [Field K] [NumberField K]

omit [Fintype I] in
/-  The integer vectors obtained by expressing a point in an integral
basis lie in the complex span of the conjugate points. -/
lemma coeff_mem (S : Submodule ℂ (I → ℂ)) (x : I → 𝓞 K)
    (hx : ∀ σ : K →+* ℂ, (fun i => σ (x i)) ∈ S)
    (j : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    (fun i => ((RingOfIntegers.basis K).repr (x i) j : ℂ)) ∈ S := by
  classical
  let a := (integralBasis K).traceDual j
  have eq : (fun i => ((RingOfIntegers.basis K).repr (x i) j : ℂ)) =
      ∑ σ : K →ₐ[ℚ] ℂ, σ a • (fun i => σ (x i)) := by
    funext i
    have h := (integralBasis K).traceDual.traceDual_repr_apply (algebraMap _ _ (x i)) j
    rw [Module.Basis.traceDual_traceDual, integralBasis_repr_apply,
      Algebra.traceForm_apply, mul_comm] at h
    have h' := congrArg (algebraMap ℚ ℂ) h
    rw [trace_eq_sum_embeddings] at h'
    simpa [a] using h'
  rw [eq]
  exact S.sum_mem fun σ _ => S.smul_mem _ (hx σ.toRingHom)

lemma annihilate_integral (S : Submodule ℂ (I → ℂ))
    (f : I → ℤ) (m : ℤ) (hm : 0 < m)
    (div : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S → m ∣ f ⬝ᵥ z)
    (g : I → ℝ)
    (dot : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ))
    (x : I → K) (int : ∀ i, IsIntegral ℤ (x i))
    (hx : ∀ σ : K →+* ℂ, (fun i => σ (x i)) ∈ S)
    (small : ∀ σ : K →+* ℂ, ‖∑ i, (g i : ℂ) * σ (x i)‖ < m) :
    ∑ i, (f i : K) * x i = 0 := by
  let y (i) : 𝓞 K := ⟨x i, int i⟩
  have : ∃ b : 𝓞 K, ∑ i, f i • y i = m • b := by
    let e := (RingOfIntegers.basis K).equivFun
    have hd (j) : m ∣ e (∑ i, f i • y i) j := by
      rw [map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      exact div (fun i => e (y i) j)
        (by simpa only [e, Module.Basis.equivFun_apply] using coeff_mem S y hx j)
    choose c hc using hd
    refine ⟨e.symm c, e.injective ?_⟩
    rw [map_smul, e.apply_symm_apply]
    exact funext hc
  obtain ⟨b, hb⟩ := this
  have eq : ∑ i, (f i : K) * x i = (m : K) * b := by
    have h := congrArg (algebraMap (𝓞 K) K) hb
    simp only [zsmul_eq_mul, map_sum, map_mul, map_intCast] at h
    exact h
  suffices b = 0 by rw [eq, this]; simp
  by_contra hn
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm hn
  apply (small σ).not_ge
  have agree : (∑ i, (f i : ℂ) * σ (x i)) = ∑ i, (g i : ℂ) * σ (x i) := by
    let B := RingOfIntegers.basis K
    have expn (i) : σ (x i) = ∑ j, (B.repr (y i) j : ℂ) * σ (B j) := by
      have h := congrArg (σ.comp (algebraMap (𝓞 K) K)) (B.sum_repr (y i)).symm
      simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast] at h
      exact h
    simp only [expn, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 1
    have h := congrArg Complex.ofReal (dot (fun i => B.repr (y i) j) (coeff_mem S y hx j))
    simpa [dotProduct] using h
  rw [← agree]
  have e : (∑ i, (f i : ℂ) * σ (x i)) = (m : ℂ) * σ b := by
    simpa only [map_sum, map_mul, map_intCast] using congrArg σ eq
  rw [e, norm_mul, Complex.norm_intCast, abs_of_pos (by positivity)]
  exact le_mul_of_one_le_right (by positivity) hσ

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 100000 in
lemma annihilate_atom (S : Submodule ℂ (I → ℂ))
    (f : I → ℤ) (m : ℤ) (hm : 0 < m)
    (div : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S → m ∣ f ⬝ᵥ z)
    (g : I → ℝ)
    (dot : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ))
    (x : I → qbar) (int : ∀ i, IsIntegral ℤ (x i))
    (hx : ∀ σ : qbar →+* ℂ, (σ ∘ x) ∈ S)
    (small : ∀ σ : qbar →+* ℂ, ‖∑ i, (g i : ℂ) * σ (x i)‖ < m) :
    (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  let E := IntermediateField.adjoin ℚ (Set.range x)
  have fd : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  have : NumberField E := @NumberField.mk _ _ _ fd
  let y : I → E := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have ext (σ : E →+* ℂ) : ∃ τ : qbar →+* ℂ, ∀ i, σ (y i) = τ (x i) := by
    let := σ.toAlgebra
    have : Algebra.IsAlgebraic E qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) E
    let g : qbar →ₐ[E] ℂ := IsAlgClosed.lift
    exact ⟨g.toRingHom, fun i => (g.commutes (y i)).symm⟩
  have h : ∑ i, (f i : E) * y i = 0 := by
    apply annihilate_integral S f m hm div g dot
    · intro i
      exact (isIntegral_algHom_iff (E.val.restrictScalars ℤ) E.val.injective).mp (int i)
    · intro σ
      obtain ⟨τ, ht⟩ := ext σ
      simp only [ht]
      exact hx τ
    · intro σ
      obtain ⟨τ, ht⟩ := ext σ
      simp only [ht]
      exact small τ
  have h' := congrArg E.val h
  simp only [map_sum, map_mul, map_intCast, map_zero] at h'
  exact h'

end Arithmetic

omit [Fintype I] in
lemma points_zero (T : Submodule ℂ (I → ℂ)) :
    (fun i => ((0 : I → ℤ) i : ℂ)) ∈ T := by
  simp only [Pi.zero_apply, Int.cast_zero]
  exact T.zero_mem

lemma points_retract (T : Submodule ℂ (I → ℂ)) :
    ∃ p : (I → ℤ) →ₗ[ℤ] (I → ℤ), (∀ z, (fun i => (p z i : ℂ)) ∈ T) ∧
      ∀ z, (fun i => (z i : ℂ)) ∈ T → p z = z := by
  let c : (I → ℤ) →ₗ[ℤ] (I → ℂ) :=
    ⟨⟨fun z i => z i, by intros; ext; simp⟩, by intros; ext; simp⟩
  let q := T.mkQ.restrictScalars ℤ ∘ₗ c
  have : Module.IsTorsionFree ℤ ((I → ℂ) ⧸ T) := Module.IsTorsionFree.trans ℂ
  obtain ⟨g, hg⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  have ker (z) : q.rangeRestrict z = 0 ↔ (fun i => (z i : ℂ)) ∈ T := by
    rw [Subtype.ext_iff]; exact Submodule.Quotient.mk_eq_zero _
  refine ⟨LinearMap.id - g ∘ₗ q.rangeRestrict, fun z => (ker _).mp ?_, fun z hz => ?_⟩
  · rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hg (q.rangeRestrict z)).symm
  · simp [(ker z).mpr hz]

lemma extend_integer (T : Submodule ℂ (I → ℂ)) (g : I → ℝ)
    (int : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
      ∃ a : ℤ, (g ⬝ᵥ fun i => (z i : ℝ)) = a) :
    ∃ f : I → ℤ, ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ) := by
  classical
  obtain ⟨p, hp, hp'⟩ := points_retract T
  choose f hf using fun i => int _ (hp (Pi.single i 1))
  refine ⟨f, fun z hz => ?_⟩
  have e : ∑ i, z i • p (Pi.single i 1) = z := by
    simp only [← map_smul, ← map_sum]
    rw [show ∑ i, z i • Pi.single i (1:ℤ) = z from by ext; simp [Pi.single_apply]]
    exact hp' z hz
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, ← hf, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  nth_rw 2 [← e]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-  The mesh lattice. -/
def mesh (S T : Submodule ℂ (I → ℂ)) (D Q : ℤ) : AddSubgroup (I → ℝ) := {
  carrier := {x | ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧ (fun i => (d i : ℂ)) ∈ T ∧
    ∀ i, x i = (z i : ℝ) / D + Q * d i}
  zero_mem' := ⟨0, 0, points_zero _, points_zero _, by simp⟩, add_mem' := by
    rintro x y ⟨z, d, hz, hd, hx⟩ ⟨w, c, hw, hc, hy⟩
    refine ⟨z+w, d+c, ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Int.cast_add]
      exact S.add_mem hz hw
    · simp only [Pi.add_apply, Int.cast_add]
      exact T.add_mem hd hc
    · intro i
      simp only [Pi.add_apply, Int.cast_add, hx, hy, add_div]
      ring
  neg_mem' := by
    rintro x ⟨z, d, hz, hd, hx⟩
    refine ⟨-z, -d, ?_, ?_, ?_⟩
    · simp only [Pi.neg_apply, Int.cast_neg]
      exact S.neg_mem hz
    · simp only [Pi.neg_apply, Int.cast_neg]
      exact T.neg_mem hd
    · intro i
      simp only [Pi.neg_apply, Int.cast_neg, hx]
      ring
}

/-  Separator against atoms of house at most `B`.
`H` is the dual search radius. Restricted variant.
-/
theorem mesh_separate_restricted [Arith.TransferLaws]
    (S T : Submodule ℂ (I → ℂ)) (sub : S ≤ T) (Y : I → ℝ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q)
    (H B : ℝ) (hH : 0 < H)
    (hgap : (Fintype.card I : ℝ) * H * B < D)
    (hfar : ¬ ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧ (fun i => (d i : ℂ)) ∈ T ∧
      ∀ i, |Y i - z i / D - Q * d i| ≤ (Fintype.card I : ℝ)^2/H) :
    ∃ (f : I → ℤ) (g : I → ℝ), (∀ i, |g i| ≤ Q * H) ∧ g ⬝ᵥ Y ≠ 0 ∧
      (∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
        ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ)) ∧
      ∀ x : I → qbar, (∀ i, IsIntegral ℤ (x i)) →
        (∀ (σ : qbar →+* ℂ) i, ‖σ (x i)‖ ≤ B) →
        (∀ σ : qbar →+* ℂ, σ ∘ x ∈ S) →
        (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  classical
  have Dpos : 0 < (D:ℝ) := by exact_mod_cast hD
  have Qpos : 0 < (Q:ℝ) := by exact_mod_cast hQ
  obtain ⟨y, hy, hdual, hnon⟩ : ∃ y : I → ℝ, (∀ i, |y i| ≤ H) ∧
      (∀ x ∈ mesh S T D Q, ∃ a : ℤ, y ⬝ᵥ x = a) ∧
      y ⬝ᵥ Y ≠ 0 := by
    by_contra! bad
    obtain ⟨x, ⟨z, d, hz, hd, heq⟩, hx⟩ :=
      Arith.TransferLaws.real (mesh S T D Q).toIntSubmodule
        Y H hH (fun y hy hd => ⟨0, by rw [bad y hy hd]; norm_num⟩)
    refine hfar ⟨z, d, hz, hd, fun i => ?_⟩
    rw [sub_sub, ← heq, abs_sub_comm]
    exact (norm_le_pi_norm (x - Y) i).trans hx
  -- Clear y's denominator on the subspace lattice.
  let g := (Q : ℝ) • y
  have hsmall (i) : |g i| ≤ Q * H := by
    simp only [g, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos Qpos]
    exact mul_le_mul_of_nonneg_left (hy i) Qpos.le
  obtain ⟨f, dot⟩ := extend_integer T g fun z hz => by
    simp only [g, smul_dotProduct, ← dotProduct_smul]
    exact hdual _ ⟨0, z, points_zero _, hz, by simp⟩
  refine ⟨f, g, hsmall, ?_, dot, ?_⟩
  · unfold g
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_ne_zero Qpos.ne' hnon
  intro x xint xhouse hx
  refine annihilate_atom S f (Q * D) (mul_pos hQ hD) ?_ g (fun z hz => dot z (sub hz)) x xint hx ?_
  · intro z hz
    have hm : (D : ℝ)⁻¹ • (fun i => (z i : ℝ)) ∈ mesh S T D Q :=
      ⟨z, 0, hz, points_zero _, by simp [div_eq_inv_mul]⟩
    obtain ⟨a, ha⟩ := hdual _ hm
    rw [dotProduct_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Dpos.ne'] at ha
    refine ⟨a, ?_⟩
    apply_fun (fun z : ℤ => (z : ℝ))
    · simp only [dot z (sub hz), g, smul_dotProduct, ha, smul_eq_mul, Int.cast_mul, mul_assoc]
    · exact Int.cast_injective
  · intro σ
    rw [Int.cast_mul]
    calc
      _ ≤ ∑ _i : I, Q * H * B := by
        refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hsmall i) (xhouse σ i) (norm_nonneg _) (by positivity)
      _ = Q * ((Fintype.card I : ℝ) * H * B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ < _ := mul_lt_mul_of_pos_left hgap Qpos

/-  Separator against atoms of house at most `B`.
`H` is the dual search radius.
-/
theorem mesh_separate [Arith.TransferLaws]
    (S : Submodule ℂ (I → ℂ)) (Y : I → ℤ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q)
    (H B : ℝ) (hH : 0 < H)
    (hgap : (Fintype.card I : ℝ) * H * B < D)
    (hfar : ¬ ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧
      ∀ i, |(Y i : ℝ) - z i / D - Q * d i| ≤ (Fintype.card I : ℝ)^2/H) :
    ∃ f : I → ℤ, (∀ i, |(f i : ℝ)| ≤ Q * H) ∧ f ⬝ᵥ Y ≠ 0 ∧
      ∀ x : I → qbar, (∀ i, IsIntegral ℤ (x i)) →
        (∀ (σ : qbar →+* ℂ) i, ‖σ (x i)‖ ≤ B) →
        (∀ σ : qbar →+* ℂ, σ ∘ x ∈ S) →
        (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  classical
  obtain ⟨f, g, hsmall, hnon, dot, ann⟩ := mesh_separate_restricted S ⊤ le_top
    (fun i => (Y i : ℝ)) D Q hD hQ H B hH hgap (by
      rintro ⟨z, d, hz, -, he⟩; exact hfar ⟨z, d, hz, he⟩)
  refine ⟨f, ?_, ?_, ann⟩
  · intro i
    have : (f i : ℝ) = g i := by
      simpa [dotProduct, Pi.single_apply] using dot (Pi.single i 1) trivial
    rw [this]; exact hsmall i
  · rw [← dot Y trivial] at hnon
    exact_mod_cast hnon

end OAI.NumberTheory.Transcendence.Tensor.Dual

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
section

/-!
# TensorPrice: non-tree and assembly.

Why do wire metrics of these prices realize plane distances? Otherwise
they'd all be trees. Then separation would give an asymptotically cheap
purchase of a crossing by planar pairings; we contradict the six papers'
robust Euclidean price and mesh separator.

Square setup analogous to Tensor/Tropical/Crossing (there for different
prices, building *towards* robust Euclidean price).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor Tensor.WireGeometry
open scoped Classical

open Filter Topology
open scoped Pointwise

namespace Square

abbrev S := Fin 4

/-  Rectangle 3×4 so diagonals are 5. -/
def put : S → Plane :=
  ![!₂[0,0], !₂[3,0], !₂[3,4], !₂[0,4]]

abbrev bridge (a b : S) := (Raw.edge ℚ a b (Fin 2)).obj
abbrev Side₁ := bridge 0 1 * bridge 2 3
abbrev Side₂ := bridge 0 3 * bridge 2 1
abbrev diagonal := (Raw.edge ℚ (0 : S) 2 (Fin 2)).prod (Raw.edge ℚ (1 : S) 3 (Fin 2))
abbrev cross := diagonal.obj

def stock : Set (Obj ℚ S) := {Side₁, Side₂}

lemma distdata :
    dist (put 0) (put 1) = 3 ∧ dist (put 2) (put 3) = 3 ∧
    dist (put 0) (put 3) = 4 ∧ dist (put 2) (put 1) = 4 ∧
    dist (put 0) (put 2) = 5 ∧ dist (put 1) (put 3) = 5 := by
  rw [show put 2 = !₂[3,4] from rfl, show put 3 = !₂[0,4] from rfl]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals rw [EuclideanSpace.dist_eq]
  all_goals apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  all_goals norm_num [put, Fin.sum_univ_two, Real.dist_eq]

lemma bridge_ne {a b : S} : bridge a b ≠ 0 := Raw.edge_ne _ _ _ _

lemma live : Live stock :=
  ⟨Side₁, .inl rfl, mul_ne_zero bridge_ne bridge_ne⟩

lemma buy (h : ∀ p : Price ℚ S, ¬ NonTree p.d) : AsymptoticSpan cross stock := by
  refine AsymptoticOrder.buy (AsymptoticOrder.of_prices {cross} stock (Set.finite_singleton _) ?_
    ((Set.finite_singleton _).insert _) live ?_) rfl
  · exact ⟨cross, rfl, mul_ne_zero bridge_ne bridge_ne⟩
  rintro p _ (rfl : _ = cross)
  have pair (a b c d : S) : p (bridge a b * bridge c d) = p.d a b + p.d c d :=
    p.mul bridge_ne bridge_ne
  have g : p cross ≤ max (p Side₁) (p Side₂) := by
    unfold cross diagonal Side₁ Side₂
    rw [Raw.prod_obj, pair, pair, pair]
    exact le_of_not_gt fun e => h p ⟨0,2,1,3,e⟩
  rcases le_max_iff.mp g with g|g
  · exact ⟨Side₁, .inl rfl, g⟩
  · exact ⟨Side₂, .inr rfl, g⟩

abbrev Cheap (b : ℝ) (r : Raw ℚ S) :=
  TP (r.lay.map put) (fun i => (r.val i : ℂ)) b

lemma cheap_res {b : ℝ} {r s : Raw ℚ S} (h : Cheap b r) (g : r.obj.Res s.obj) :
    Cheap b s :=
  h.res (Obj.res_obj.mp ((g.map put).base (Rat.castHom ℂ)))

/-  Objects cheap after square placement, also integral and tiny.
Here `f=1` to charge for format size before masking, `f=0` afterwards. -/
def Safe (f a b : ℝ) (x : Obj ℚ S) :=
  ∀ r : Raw ℚ S, r.obj = x →
    (∀ i, ShortEntry (a - f * bits r.X) (r.val i)) ∧ Cheap b r

variable {f a b a' b' : ℝ} {x y : Obj ℚ S}

lemma safe {r : Raw ℚ S} (t : ∀ i, ShortEntry (a - f * bits r.X) (r.val i)) (h : Cheap b r) :
    Safe f a b r.obj := by
  intro s g
  refine ⟨fun i => ?_,cheap_res h (g ▸ Obj.Res.refl _)⟩
  by_cases z : s.obj = 0
  · rw [Raw.obj_zero.mp z]
    exact ShortEntry.zero _
  obtain ⟨e,-,v⟩ := Raw.iso_of g z
  rw [v, bits_congr e]
  exact t _

lemma Safe.mul (h : Safe f a b x) (h' : Safe f a' b' y) :
    Safe f (a + a') (b + b') (x * y) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  obtain ⟨t,c⟩ := h r rfl
  obtain ⟨t',c'⟩ := h' s rfl
  rw [← Raw.prod_obj]
  apply safe
  · rintro ⟨i,j⟩
    have : Nonempty r.X := ⟨i⟩
    have : Nonempty s.X := ⟨j⟩
    change ShortEntry (_ - _ * bits (r.X × s.X)) (r.val i * s.val j)
    rw [bits_prod, mul_add, add_sub_add_comm]
    exact (t _).mul (t' _)
  · change TP ((r.lay.prod _).map _) _ _
    rw [Layout.map_prod]
    exact (c.tmul c').congr fun i => (Rat.cast_mul ..).symm

lemma Safe.one : Safe f 0 0 1 := by
  rw [← Raw.one_obj]
  apply safe
  · intro i
    rw [bits_subsingleton, mul_zero, sub_zero]
    exact ShortEntry.one
  · exact TP.const ((Raw.one ℚ S).lay.map _) (1 : ℚ)

lemma Safe.mask {r s : Raw ℚ S} (h : Safe 1 a b r.obj) (m : Mask r s) : Safe 0 a b s.obj := by
  obtain ⟨t,c⟩ := h r rfl
  refine safe (fun j => ?_) (cheap_res c m.res)
  obtain ⟨k,-,k01,e⟩ := m
  let := Fintype.ofFinite r.X
  rw [e, finsum_eq_sum_of_fintype]
  apply ShortEntry.mono (ShortEntry.sum (a := a - 1 * bits r.X) _ _) (by linarith)
  intro i
  rcases k01 (i,j) with v|v
  · rw [v, Int.cast_zero, mul_zero]
    exact ShortEntry.zero _
  · rw [v, Int.cast_one, mul_one]
    exact t i

lemma bit : bits (Fin 2) = 1 := by norm_num [bits_eq]

lemma safe_bridge {a b : S} (h : dist (put a) (put b) ≤ 4) : Safe 1 2 4 (bridge a b) := by
  apply safe
  · intro i
    change ShortEntry (2-1*bits (Fin 2 × Fin 2)) (wire (Fin 2) ℚ i)
    norm_num [bits_prod, bit]
    unfold wire
    split
    · exact ShortEntry.one
    · exact ShortEntry.zero _
  · change TP ((Layout.wire ..).map put) (fun i => (wire _ ℚ i : ℂ)) _
    simp only [Layout.wire, Layout.map_prod, Layout.map_atom]
    exact ((tp_wire (put a) (put b) (Fin 2)).mono (by rwa [bit, mul_one])).congr
      fun i => by unfold wire; split <;> simp

def SafeAt (f : ℝ) (m : ℕ) (x : Obj ℚ S) :=
  Safe f (4*m) (8*m) x

lemma safeAt_mul {m n : ℕ} (h : SafeAt f m x) (g : SafeAt f n y) : SafeAt f (m+n) (x*y) := by
  simpa [SafeAt,mul_add] using Safe.mul h g

lemma safeAt_one : SafeAt f 0 1 := by
  simpa [SafeAt] using Safe.one (f := f)

lemma stocked {m : ℕ} (h : x ∈ stock^m) : SafeAt 1 m x := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Set.mem_one] at h
    exact h.symm ▸ safeAt_one
  | succ m ih =>
    rw [pow_succ] at h
    obtain ⟨y,hy,z,hz,rfl⟩ := h
    apply safeAt_mul (ih hy)
    unfold SafeAt
    rw [show 4 * ((1:ℕ):ℝ) = 2+2 by norm_num, show 8 * ((1:ℕ):ℝ) = 4+4 by norm_num]
    obtain ⟨h₁,h₂,h₃,h₄,-⟩ := distdata
    rcases hz with (rfl|hz)
    · exact (safe_bridge (by linarith)).mul (safe_bridge (by linarith))
    · obtain rfl : z = Side₂ := hz
      exact (safe_bridge h₃.le).mul (safe_bridge h₄.le)

def alphabet : Alpha ℚ S := {p | SafeAt 0 p.1 p.2}

lemma receives : Receives alphabet stock := by
  intro m _ x hx
  obtain ⟨r,rfl⟩ := x.exists_rep
  refine ⟨r,rfl,fun n _ s h => Safe.mask (stocked ?_) h⟩
  rw [Raw.power_obj, pow_mul]
  exact Set.pow_mem_pow hx

lemma safe_word {n : ℕ} (h : x ∈ Words alphabet n) : SafeAt 0 n x :=
  word_induction h safeAt_one (fun _ _ _ g => g) (fun _ _ _ _ => safeAt_mul)

abbrev X := diagonal.X
abbrev I (n : ℕ) := Fin n → X
abbrev layout : Layout Plane X := diagonal.lay.map put
abbrev Y : X → ℂ := tmul (wire (Fin 2) ℂ) (wire (Fin 2) ℂ)
abbrev Yn (n : ℕ) : I n → ℤ := tpow (tmul (wire (Fin 2) ℤ) (wire (Fin 2) ℤ)) n

variable {n : ℕ}

lemma bitsI (n) : bits (I n) = 4*n := by
  change bits (Fin n → (Fin 2 × Fin 2) × Fin 2 × Fin 2) = _
  simp only [bits_fun,bits_prod,bit,Nat.card_fin]
  ring

lemma cardI (n) : (Fintype.card (I n) : ℝ) = 2 ^ (4*n) := by
  rw [← rpow_bits, bitsI, ← Real.rpow_natCast]
  norm_cast

lemma target : IsTarget layout Y 10 := by
  have z := (IsTarget.wire (put 0) (put 2) (Fin 2)).prod
    (IsTarget.wire (put 1) (put 3) (Fin 2))
  obtain ⟨-,-,-,-,d,d'⟩ := distdata
  rw [d,d',bit, mul_one, show (5+5:ℝ) = 10 by norm_num] at z
  change IsTarget (((Layout.wire ..).prod (Layout.wire ..)).map put) _ _
  simpa only [Layout.wire,Layout.map_prod,Layout.map_atom] using z

lemma YnQ (i : I n) : (Yn n i : ℚ) = (diagonal.power n).val i := by
  change _ = tpow (tmul (wire _ ℚ) (wire _ ℚ)) n i
  simp [Yn,tpow,wire,apply_ite]
  refine Finset.prod_congr rfl fun _ _ => ?_
  split_ifs <;> rfl

lemma YnC (i : I n) : (Yn n i : ℂ) = tpow Y n i := by
  simp [Yn,Y,tpow,wire,apply_ite]
  refine Finset.prod_congr rfl fun _ _ => ?_
  split_ifs <;> rfl

lemma width (n) : Width (layout.pow n).supp 7 := by
  obtain ⟨a,b,c,d,-⟩ := distdata
  have h := width_quad (put 0) (put 1) (put 2) (put 3)
  rw [dist_comm (put 3),dist_comm (put 1),a,b,c,d] at h
  norm_num at h
  apply h.subset
  refine (layout.supp_pow n).trans ?_
  rw [layout, Layout.supp_map]
  rintro _ ⟨i,-,rfl⟩
  fin_cases i <;> simp

def GoodSpace (n : ℕ) (V : Submodule ℂ (I n → ℂ)) :=
  ∀ t ∈ V, TP (layout.pow n) t (9*n)

def gap (n : ℕ) (V : Submodule ℂ (I n → ℂ)) :=
  ¬ ∃ z d : I n → ℤ, (fun i => (z i : ℂ)) ∈ V ∧
      ∀ i, |(Yn n i : ℝ) - z i / (↑((2:ℤ)^(22*n)) : ℝ) - ↑((2:ℤ)^(400*n)) * d i| ≤
        (Fintype.card (I n) : ℝ)^2 / 2^(13*n)

lemma far [RobustPrice] : ∀ᶠ n in atTop, ∀ V, GoodSpace n V → gap n V := by
  filter_upwards [RobustPrice.obstruction target (u := 22) (v := 400) (g := 1) (h := 18)
    (by norm_num) (by norm_num) (by norm_num)] with n h
  rintro V good ⟨z,d,mem,close⟩
  apply h
  refine ⟨(fun i => z i / (2:ℂ)^(22*n)), (fun i => (2:ℂ)^(400*n) * d i),
    ?_, ?_, fun i => ⟨_,rfl⟩, fun i => ⟨_,rfl⟩, ?_⟩
  · rw [show (10-1:ℝ)=9 by norm_num]
    apply good
    simp only [div_eq_inv_mul]
    exact V.smul_mem _ mem
  · exact (tp_format (width n) _).mono (by rw [bitsI]; linarith)
  · refine le_trans (Finset.sum_le_sum (g := fun _ =>
      (Fintype.card (I n) : ℝ)^2 / 2^(13*n)) fun i _ => ?_) ?_
    · have t := close i
      rw [← Real.norm_eq_abs, ← Complex.norm_real] at t
      push_cast at t
      rwa [← YnC]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardI, ← mul_div_assoc,
        ← pow_mul, ← pow_add, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add,
        show 4*n + 4*n*2 + n = 13*n by omega]

lemma needle [Arith.TransferLaws] (hn : 0 < n)
    (V : Submodule ℂ (I n → ℂ)) (h : gap n V) :
    ∃ f : I n → ℚ, (∀ i, ShortEntry (413*n) (f i)) ∧
      ∑ i, f i * (diagonal.power n).val i ≠ 0 ∧
      ∀ w : I n → ℚ, (∀ i, ShortEntry (4*n) (w i)) → (fun i => (w i : ℂ)) ∈ V →
        ∑ i, f i * w i = 0 := by
  obtain ⟨f,b,ne,ann⟩ := Dual.mesh_separate V (Yn n) (2^(22*n)) (2^(400*n))
    (by positivity) (by positivity) (2^(13*n)) (2^(4*n)) (by positivity)
    (by rw [cardI, ← pow_add, ← pow_add]; push_cast
        exact pow_lt_pow_right₀ (by norm_num) (by omega)) h
  refine ⟨(fun i => f i),fun i => ShortEntry.int _ ((b i).trans ?_),?_,fun w t m => ?_⟩
  · push_cast
    rw [← pow_add, ← Real.rpow_natCast]
    push_cast
    exact le_of_eq (by ring_nf)
  · rw [← show (fun i => (Yn n i : ℚ)) = (diagonal.power n).val from funext YnQ]
    unfold dotProduct at ne
    beta_reduce
    exact_mod_cast ne
  · have p := ann (fun i => (w i : qbar))
      (fun i => (t i inferInstance).1.map ((Rat.castHom qbar).toIntAlgHom))
      (fun σ i => by
        rw [map_ratCast, ← Real.rpow_natCast]
        push_cast
        exact (t i inferInstance).2 (Rat.castHom ℂ))
      (fun σ => by simpa only [Function.comp_def,map_ratCast] using m)
    apply (Rat.castHom qbar).injective
    simpa [dotProduct] using p

lemma nonTree [Arith.TransferLaws] [RobustPrice] :
    ∃ p : Price ℚ S, NonTree p.d := by
  by_contra! h
  obtain ⟨D,-,sub,bought⟩ := (buy h).mask live receives 413 (by norm_num) (1/8) (by norm_num)
  obtain ⟨n,hn,gaps,tk⟩ := ((eventually_gt_atTop 0).and (far.and bought)).exists
  rw [one_mul, zero_add] at tk
  obtain ⟨W,card,mem,test⟩ := tk (I n) (diagonal.power n).lay (diagonal.power n).val
    (diagonal.power_obj n)
  have hm (w) (hw : w ∈ W) :
      (∀ i, ShortEntry (4*n) (w i)) ∧ TP (layout.pow n) (fun i => (w i : ℂ)) (8*n) := by
    obtain ⟨t,p⟩ := safe_word (words_mono sub (mem w hw)) _ rfl
    rw [zero_mul, sub_zero] at t
    change TP ((Layout.pi (fun _ => diagonal.lay)).map _) _ _ at p
    rw [Layout.map_pi] at p
    exact ⟨t,p⟩
  let G (w : W) (i : I n) := (w.val i : ℂ)
  let V := Submodule.span ℂ (Set.range G)
  have good : GoodSpace n V := by
    intro z m
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp m
    rw [Finset.sum_fn]
    apply (TP.sum (width n) (fun w : W => (hm _ w.2).2.smul (c w))).mono
    have b : bits W ≤ 1/8*n := by
      cases isEmpty_or_nonempty (↥W)
      · rw [bits_subsingleton]; positivity
      · rwa [bits_le_iff, Fintype.card_coe]
    linarith
  obtain ⟨f,t,ne,ann⟩ := needle hn V (gaps _ good)
  exact ne (test f t fun w m => ann w (hm _ m).1
    (Submodule.subset_span (Set.mem_range_self (⟨w,m⟩ : W))))

end Square

lemma plane [Arith.TransferLaws] [RobustPrice] [PriceGeometry] (K : Type) [Field K] [CharZero K] :
    ∃ q : Price K Plane, q.d = dist := by
  obtain ⟨p,h⟩ := Square.nonTree
  have : Cube.Geodesic.Geometry ℚ := ⟨wirelaws (Rat.castHom ℂ), Price.compact, stretch⟩
  obtain ⟨u,e⟩ := Cube.Geodesic.plane p h
  obtain ⟨q,g⟩ := extend_field (Rat.castHom K) u
  exact ⟨q, (extended_d _ u q g).trans e⟩

theorem of_estimates [Arith.TransferLaws] [RobustPrice] [PriceGeometry] :
    Laws where
  splice := splice
  compare := AsymptoticOrder.of_prices
  wirelaws := wirelaws
  stretch := stretch
  plane K := plane K
  compact := Price.compact
  lift := extend_field
  profile := profile
  summation p := p.summation
  wire p a b _ := p.edge a b
  label p := fun g _ => p.label g
  width_mono p := fun _ _ => p.width_mono
  d_width p := p.d_width
  width_star p := p.width_star
  cost p r := p.cost r
  colocate := Price.colocate
  move := Price.move

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

end
end
end

