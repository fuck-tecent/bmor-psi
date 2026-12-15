import Conjectures.Cuts.Refuteb00060f70a9973a6abaef17e.SeedBounds567

section
/- Single-block laws for P. Liu, Erdős 567, §§4.2–4.3.
   Every relative constraint is evaluated after fixing the layers and translations. -/

namespace PL567.Lift
open Finset Scale
open scoped Classical
noncomputable section

variable (S K : Type) [Field K] [Fintype S] [Fintype K] [Nonempty (S ≃ K)]
  (q : ℕ) (he : 1 ≤ q)

include he in
lemma activation_valid {A : Type} : Valid (fun _ : A => activation q) := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast he
  intro _
  exact ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,Real.rpow_le_one_of_one_le_of_nonpos hq
    (by norm_num [a,eta,gamma])⟩

def lamps (K : Type) [Field K] [Fintype K] (q : ℕ) (he : 1 ≤ q) :
    Law (Finset (Fin 24 × Line K)) :=
  Law.coin univ (fun _ => activation q) (activation_valid q he)

def random (S K : Type) [Field K] [Fintype S] [Fintype K] [Nonempty (S ≃ K)]
    (q : ℕ) (he : 1 ≤ q) : Law (Draw S K) :=
  (Law.uniform (Fin 24 → S ≃ K)).prod ((Law.uniform (S → Addr K)).prod (lamps K q he))

lemma P_lamps (A : Finset (Fin 24 × Line K)) :
    (lamps K q he).P (fun t => A ⊆ t) = activation q ^ A.card := by
  rw [lamps,Law.P_coin]
  exact (cost_prod (subset_univ A) (fun _ => activation q)).trans (by simp)

variable {S K}

def lit (β : K) (ω : Draw S K) (z : S) (A : Finset (Fin 24 × Line K)) : Prop :=
  ∀ u ∈ A, (u.1,absLine β ω z u.1 u.2) ∈ ω.2.2

omit [Fintype S] [Fintype K] [Nonempty (S ≃ K)] in
lemma abs_inj (β : K) (ω : Draw S K) (z : S) :
    Function.Injective (fun u : Fin 24 × Line K => (u.1,absLine β ω z u.1 u.2)) := by
  rintro ⟨i,l⟩ ⟨j,m⟩ h
  have hi : i = j := congrArg Prod.fst h
  subst j
  exact Prod.ext rfl (absLine_inj β ω z i (congrArg Prod.snd h))

omit [Nonempty (S ≃ K)] [Fintype S] in
lemma P_lit_fixed (β : K) (f : Fin 24 → S ≃ K) (τ : S → Addr K) (z : S)
    (A : Finset (Fin 24 × Line K)) :
    (lamps K q he).P (fun t => lit β (f,τ,t) z A) = activation q ^ A.card := by
  let ϕ := fun u : Fin 24 × Line K => (u.1,absLine β (f,τ,∅) z u.1 u.2)
  have hf : Function.Injective ϕ := abs_inj β (f,τ,∅) z
  rw [←card_image_of_injective A hf,←P_lamps K q he]
  apply Law.P_congr
  intro t
  exact (Finset.image_subset_iff).symm

lemma P_lit (β : K) (z : S) (A : Finset (Fin 24 × Line K)) :
    (random S K q he).P (fun ω => lit β ω z A) = activation q ^ A.card := by
  rw [random,Law.P_prod]
  simp only [Law.P_prod,P_lit_fixed,Law.E_const]

lemma P_prescribed (β : K) {u z : S} (hu : z ≠ u) (δ : Fin 24 → K)
    (A : Finset (Fin 24 × Line K)) (hk : Fintype.card K = q) (hq : 2 ≤ q) :
    (random S K q he).P (fun ω => (∀ i, ω.1 i u - ω.1 i z = δ i) ∧ lit β ω z A) ≤
      (2/(q:ℝ))^24 * activation q ^ A.card := by
  let F := fun f : Fin 24 → S ≃ K => ∀ i, f i u - f i z = δ i
  have hu' : (Law.uniform (Fin 24 → S ≃ K)).P F ≤ (2/(q:ℝ))^24 := by
    simpa [F,hk] using Layer.prescribed hu δ (by omega)
  have hn := (activation_valid q he (A:=Unit) ()).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu' (pow_nonneg hn _))
  rw [random,Law.P_prod,mul_comm _ (activation q ^ A.card),Law.P,← Law.E_scale]
  apply Law.E_mono
  intro f
  rw [Law.P_prod]
  by_cases hh : F f
  · simp only [show (∀ i, f i u - f i z = δ i) from hh, forall_const, true_and, P_lit_fixed, Law.E_const,
      hh,ite_true,mul_one,le_refl]
  · simp only [show ¬ (∀ i, f i u - f i z = δ i) from hh, false_and, Law.P_false, Law.E_const,
      hh,ite_false,mul_zero,le_refl]


def requests (β : K) (p : Fin 24 → Geo.Cell K) (P : Fin 24 → Finset (Geo.Dir K)) :
    Finset (Fin 24 × Line K) :=
  (univ.sigma P).image fun u => (u.1,u.2,foot β u.2 (p u.1))

omit [Fintype S] [Fintype K] [Nonempty (S ≃ K)] in
lemma requests_card (β : K) (p : Fin 24 → Geo.Cell K) (P : Fin 24 → Finset (Geo.Dir K)) :
    (requests β p P).card = ∑ i, (P i).card := by
  rw [requests,card_image_of_injective,card_sigma]
  rintro ⟨i,d⟩ ⟨j,f⟩ h
  have h₁ : i = j := congrArg Prod.fst h
  have h₂ : d = f := congrArg (fun x => x.2.1) h
  subst j f
  rfl

omit [Fintype S] [Fintype K] [Nonempty (S ≃ K)] in
lemma requests_lit (β : K) (ω : Draw S K) (z : S)
    (p : Fin 24 → Geo.Cell K) (P : Fin 24 → Finset (Geo.Dir K)) :
    lit β ω z (requests β p P) ↔
      ∀ i, ∀ d ∈ P i, (i,absLine β ω z i (d,foot β d (p i))) ∈ ω.2.2 := by
  constructor
  · intro h i d hd
    exact h _ (mem_image.mpr ⟨⟨i,d⟩,mem_sigma.mpr ⟨mem_univ _,hd⟩,rfl⟩)
  · intro h u hu
    obtain ⟨⟨i,d⟩,hi,rfl⟩ := mem_image.mp hu
    exact h i d (mem_sigma.mp hi).2

lemma P_lineOn (β : K) (z : S) (l : Path K) :
    (random S K q he).P (fun ω => lineOn β ω z l) = activation q ^ 24 := by
  let A := (univ : Finset (Fin 24)).image fun i => (i,l i)
  have hn : A.card = 24 := by
    rw [card_image_of_injective _ (fun i j h => congrArg Prod.fst h)]
    simp
  refine (Law.P_congr (G:=fun ω => lit β ω z A) ?_).trans ?_
  · intro ω
    simp [lit,A,lineOn,active,absPath]
  · rw [P_lit,hn]

lemma E_card {X I : Type} [Fintype X] [Fintype I] (D : Law X) (F : I → X → Prop) :
    D.E (fun x => ((univ.filter fun i => F i x).card:ℝ)) = ∑ i, D.P (F i) := by
  unfold Law.E Law.P
  simp only [Law.E]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i x => D.prob x *
    (if F i x then 1 else 0))]
  exact sum_congr rfl fun x _ => by rw [←mul_sum,sum_boole]

theorem E_countCells (β : K) (G : SimpleGraph S) (z : S)
    (p : Fin 24 → Geo.Cell K) (P : Fin 24 → Finset (Geo.Dir K))
    (hk : Fintype.card K = q) (hq : 2 ≤ q) :
    (random S K q he).E (fun ω => (countCells β G ω z p P:ℝ)) ≤
      ((univ.filter (G.Adj z)).card:ℝ) *
        ((2/(q:ℝ))^24 * activation q ^ ∑ i, (P i).card) := by
  let A := requests β p P
  let F := fun a (ω : Draw S K) => G.Adj z a ∧ (∀ i, p i 3 = ω.1 i a - ω.1 i z) ∧
    ∀ i, ∀ d ∈ P i, (i,absLine β ω z i (d,foot β d (p i))) ∈ ω.2.2
  let c := (2/(q:ℝ))^24 * activation q ^ ∑ i, (P i).card
  have ec : (∑ a : S, if G.Adj z a then c else 0) = ((univ.filter (G.Adj z)).card:ℝ) * c :=
    by rw [←sum_filter,sum_const,nsmul_eq_mul]
  have e1 : (fun ω : Draw S K => (countCells β G ω z p P:ℝ)) =
      fun ω => ((univ.filter fun i => F i ω).card:ℝ) := by
    funext ω
    unfold countCells
    congr 2
  rw [e1]
  refine le_trans (b:=∑ a : S, (random S K q he).P (F a)) ?_ (le_trans ?_ ec.le)
  · refine le_of_eq (Eq.trans ?_ (E_card (random S K q he) F))
    congr 1
    funext ω
    congr 2
    ext i
    simp only [mem_filter]
  apply sum_le_sum
  intro a _
  by_cases e : G.Adj z a
  · rw [ite_eq_left e]
    have he' := P_prescribed q he β e.ne (fun i => p i 3) A hk hq
    rw [show A.card = ∑ i, (P i).card from requests_card β p P] at he'
    refine le_trans (Law.P_mono ?_) he'
    intro ω h
    exact ⟨fun i => (h.2.1 i).symm,(requests_lit β ω z p P).mpr h.2.2⟩
  · rw [ite_eq_right e]
    have hz : F a = fun _ => False := by funext ω; simp [F,e]
    rw [hz,Law.P_false]

end
end PL567.Lift
end

section
/- P. Liu, Erdős 567, Lemma 6.2. Rather than exposing the line of an
   endpoint pair, sum disjoint events over all product lines. For each
   fixed line the translations give uniform independent seed addresses. -/

namespace PL567.Lift
open Finset Scale
open scoped Classical
noncomputable section

variable {S K : Type} [Field K] {a b : S} {x y : Addr K}

lemma tag_unique {β : K} {ω : Draw S K} {u v : Path K} (hab : a ≠ b)
    (ha : pointAt β ω u a = pointAt β ω v a)
    (hb : pointAt β ω u b = pointAt β ω v b) : u = v := by
  funext i
  have eq (z : S) (hz : pointAt β ω u z = pointAt β ω v z) :
      ray β (u i) (ω.1 i z) = ray β (v i) (ω.1 i z) := by
    rw [←cell_pointAt β ω u z i,hz,cell_pointAt]
  have ne : ω.1 i b ≠ ray β (u i) (ω.1 i a) 3 := by
    rw [ray_last]
    exact (ω.1 i).injective.ne hab.symm
  have ed : (u i).1 = (v i).1 := by
    apply Geo.trace_inj (β:=β) ne
    conv => rhs; rw [eq a ha]
    simp only [ray,Geo.trace_trace]
    exact eq b hb
  apply Prod.ext ed
  rw [←foot_ray β (u i) (ω.1 i a),ed,eq a ha,foot_ray]

def avoids (O : S → Addr K → S → Addr K → Prop) (β : K) (ω : Draw S K) (tag : Path K) : Prop :=
  Layer.unobstructed O (pointAt β ω tag)

def kept (O : S → Addr K → S → Addr K → Prop) (β : K) (a b : S) (x y : Addr K)
    (ω : Draw S K) (tag : Path K) : Prop :=
  active ω tag ∧ pointAt β ω tag a = x ∧ pointAt β ω tag b = y ∧ avoids O β ω tag

variable [Fintype K] [Fintype S] [Nonempty (S ≃ K)]
    {O : S → Addr K → S → Addr K → Prop} {q : ℕ}

omit [Field K] [Fintype S] [Nonempty (S ≃ K)] in
lemma addr_card (hk : Fintype.card K = q) : Fintype.card (Addr K) = Scale.M q := by
  simp [Addr,Space,hk,M_eq,←pow_mul]

omit [Fintype S] [Nonempty (S ≃ K)] in
lemma path_card (hk : Fintype.card K = q) :
    Fintype.card (Path K) = ((q-1)*q*q^3)^24 := by
  simp [Path,Line,Geo.Dir,Space,Fintype.card_units,hk]

omit [Fintype S] [Nonempty (S ≃ K)] in
lemma path_mass (hk : Fintype.card K = q) (hq : 2 ≤ q) :
    1 / ((2:ℝ)^25 * (Scale.b q:ℝ)) ≤
      (Fintype.card (Path K):ℝ) * ((1 / (Fintype.card (Addr K):ℝ))^2 / 2) := by
  have hp : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0:ℝ) < q := by linarith
  have hline : (q:ℝ)^5 / 2 ≤ ((q:ℝ)-1)*q*(q:ℝ)^3 := by
    linarith only [mul_le_mul_of_nonneg_right hp (pow_pos hpos 4).le]
  have hp' := pow_le_pow_left₀ (by positivity : 0 ≤ (q:ℝ)^5/2) hline 24
  rw [path_card hk,addr_card hk,Scale.M_eq,Scale.b]
  push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp' (by positivity))
  field_simp
  exact le_of_eq (by ring)

variable (q : ℕ) (he : 1 ≤ q)

omit [Fintype S] [Nonempty (S ≃ K)] in
lemma active_prob (f : Fin 24 → S ≃ K) (τ : S → Addr K) (tag : Path K) :
    (lamps K q he).P (fun t => active (f,τ,t) tag) = activation q ^ 24 := by
  let A := (univ : Finset (Fin 24)).image fun i => (i,tag i)
  have hc : A.card = 24 := by
    rw [card_image_of_injective _ (fun i j h => congrArg Prod.fst h)]
    simp
  refine (Law.P_congr (G:=fun t => A ⊆ t) ?_).trans ?_
  · intro t
    simp [A,active,image_subset_iff]
  · rw [P_lamps,hc]

omit [Nonempty (S ≃ K)] in
lemma translated (β : K) (f : Fin 24 → S ≃ K) (tag : Path K) (F : (S → Addr K) → Prop) :
    (Law.uniform (S → Addr K)).P (fun τ => F (pointAt β (f,τ,∅) tag)) =
      (Law.uniform (S → Addr K)).P F := by
  let g := fun τ : S → Addr K => pointAt β (f,τ,∅) tag
  have h : Function.Involutive g := by
    intro τ
    funext s
    exact sub_sub_cancel _ _
  unfold Law.P Law.E
  refine Fintype.sum_equiv (Equiv.ofBijective g h.bijective) _ _ ?_
  intro τ
  rfl

lemma fixed_tag (β : K) (a b : S) (x y : Addr K) (O : S → Addr K → S → Addr K → Prop)
    (tag : Path K) :
    (random S K q he).P (fun ω => kept O β a b x y ω tag) =
    activation q ^ 24 * (Law.uniform (S → Addr K)).P
      (fun f => Layer.pin a b x y f ∧ Layer.unobstructed O f) := by
  let F := fun f => Layer.pin a b x y f ∧ Layer.unobstructed O f
  rw [random,Law.P_prod]
  conv => rhs; rw [←Law.E_const (Law.uniform (Fin 24 → S ≃ K))
    (activation q ^ 24 * (Law.uniform (S → Addr K)).P F)]
  apply congrArg
  funext f
  rw [Law.P_prod]
  conv => rhs; rw [←translated β f tag F,Law.P,←Law.E_scale]
  apply congrArg
  funext τ
  by_cases h : F (pointAt β (f,τ,∅) tag)
  · rw [ite_eq_left h,mul_one,←active_prob q he f τ tag]
    exact Law.P_congr fun t => ⟨fun g => g.1,fun g => ⟨g,h.1.1,h.1.2,h.2⟩⟩
  · rw [ite_eq_right h,mul_zero]
    exact (Law.P_congr (G:=fun _ => False)
      (fun t => ⟨fun g => h ⟨⟨g.2.1,g.2.2.1⟩,g.2.2.2⟩,False.elim⟩)).trans (Law.P_false _)

lemma hit_decomp (β : K) (hab : a ≠ b) (x y : Addr K) (O : S → Addr K → S → Addr K → Prop) :
    (random S K q he).P (fun ω => ∃ tag, kept O β a b x y ω tag) =
      ∑ tag : Path K, (random S K q he).P (fun ω => kept O β a b x y ω tag) := by
  unfold Law.P Law.E
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : ∃ tag, kept O β a b x y ω tag
  · obtain ⟨tag,ht⟩ := h
    rw [sum_eq_single tag]
    · simp [ht,show ∃ t, kept O β a b x y ω t from ⟨tag,ht⟩]
    · intro u _ hu
      have hn : ¬kept O β a b x y ω u :=
        fun hh => hu (tag_unique hab (hh.2.1.trans ht.2.1.symm) (hh.2.2.1.trans ht.2.2.1.symm))
      simp [hn]
    · simp
  · have hn : ∀ t, ¬kept O β a b x y ω t := not_exists.mp h
    simp [hn]

theorem keep_bound (β : K) (hab : a ≠ b) (hxy : ¬O a x b y) (hs : Layer.sym O)
    (ht : ∀ c t d, ((univ.filter (O c t d)).card:ℝ) ≤ (M q:ℝ) / (q:ℝ)^9)
    (hS : Fintype.card S = q) (hk : Fintype.card K = q) (hq : 2 ≤ q) :
    activation q ^ 24 / (2^25 * (Scale.b q:ℝ)) ≤
      (random S K q he).P (fun ω => ∃ tag, kept O β a b x y ω tag) := by
  have hp : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0:ℝ) < q := by linarith
  have ho : Layer.thin O (1 / (q:ℝ)^9) := by
    intro c t d
    rw [Law.P_uniform,addr_card hk]
    have hm : 0 < (M q:ℝ) := by rw [M_eq,Nat.cast_pow]; positivity
    rw [div_le_iff₀ hm,one_div,inv_mul_eq_div]
    exact ht c t d
  have hu : (Fintype.card S:ℝ)^2 * (1 / (q:ℝ)^9) ≤ 1/2 := by
    rw [hS,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    have hh : 2 ≤ (q:ℝ)^7 := hp.trans (le_self_pow₀ (by linarith) (by decide))
    rw [show 9 = 2+7 by decide,pow_add]
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (q:ℝ))]
  have hr := Layer.pinned ho hs (by positivity) hxy hab hu
  have hn := pow_nonneg (activation_valid q he (A:=Unit) ()).1 24
  rw [hit_decomp q he β hab x y O]
  simp only [fixed_tag,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_left_comm (Fintype.card (Path K):ℝ),div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ((path_mass hk hq).trans
    (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))) hn

end
end PL567.Lift
end

section
/- Uniform permutation bounds via transpositions and factorial moments.
   Here constraints on proposed images may depend on previously exposed images.
   Nothing is assumed independent, even when every trial has a common center. -/
namespace PL567.Position
open Finset
open scoped Classical
noncomputable section
variable {U I : Type} [Fintype U]

abbrev space (U : Type) [Fintype U] := (Fintype.card (Equiv.Perm U) : ℝ)

lemma swap_count (P : Equiv.Perm U → Prop) (K : Finset U) (x : U)
    (s : Equiv.Perm U → Finset U) {B : ℝ} (hx : x ∉ K)
    (past : ∀ σ τ : Equiv.Perm U, (∀ z ∈ K, τ z = σ z) → P σ → P τ ∧ s τ = s σ)
    (size : ∀ σ, ((s σ).card : ℝ) ≤ B) :
    cnt (fun σ => P σ ∧ σ x ∈ s σ) * ((Fintype.card U : ℝ) - K.card) ≤ cnt P * B := by
  let E := univ.filter P
  let G := univ.filter (fun σ => P σ ∧ σ x ∈ s σ)
  let J := univ \ K
  let turn := fun (σ : Equiv.Perm U) (y : U) => (Equiv.swap x y).trans σ
  let f : (Equiv.Perm U × U) → Σ _ : Equiv.Perm U, U :=
    fun p => ⟨turn p.1 p.2, p.1 x⟩
  let g : (Σ _ : Equiv.Perm U, U) → Equiv.Perm U × U :=
    fun p => (turn p.1 (p.1.symm p.2),p.1.symm p.2)
  have gf : Function.LeftInverse g f := by
    rintro ⟨σ,y⟩
    have h : (turn σ y).symm (σ x) = y := (Equiv.symm_apply_eq _).mpr
      (by simp [turn])
    change (turn (turn σ y) ((turn σ y).symm (σ x)),(turn σ y).symm (σ x)) = (σ,y)
    rw [h]
    congr 1
    ext z
    exact congrArg σ (Equiv.swap_apply_self x y z)
  have maps : Set.MapsTo f ↑(G ×ˢ J) ↑(E.sigma s) := by
    rintro ⟨σ,y⟩ h
    obtain ⟨hs,hy⟩ := mem_product.mp h
    obtain ⟨hσ,ha⟩ := (mem_filter.mp hs).2
    have eqs : ∀ z ∈ K, turn σ y z = σ z := by
      intro z hz
      have zy : z ≠ y := by rintro rfl; exact (mem_sdiff.mp hy).2 hz
      have zx : z ≠ x := by rintro rfl; contradiction
      simp [turn,Equiv.swap_apply_of_ne_of_ne zx zy]
    obtain ⟨ok,e⟩ := past σ (turn σ y) eqs hσ
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,ok⟩, e.symm ▸ ha⟩
  have key := card_le_card_of_injOn f maps gf.injective.injOn
  rw [card_product,card_sigma] at key
  have hj : (J.card:ℝ) = (Fintype.card U : ℝ) - K.card := by
    rw [show J = univ \ K from rfl,card_sdiff_of_subset (subset_univ _),
      Nat.cast_sub (card_le_card (subset_univ _)),card_univ]
  rw [← hj]
  calc
    cnt (fun σ => P σ ∧ σ x ∈ s σ) * J.card =
        (G.card:ℝ) * J.card := by
      unfold cnt
      congr 3
      ext σ; simp [G]
    _ ≤ ((∑ σ ∈ E, (s σ).card : ℕ):ℝ) := by exact_mod_cast key
    _ = ∑ σ ∈ E, ((s σ).card:ℝ) := by simp
    _ ≤ ∑ _ ∈ E, B := sum_le_sum fun σ _ => size σ
    _ = cnt P * B := by rw [sum_const,nsmul_eq_mul];rfl

lemma swap_bound (P : Equiv.Perm U → Prop) (K : Finset U) (x : U)
    (s : Equiv.Perm U → Finset U) {B : ℝ} (hx : x ∉ K)
    (small : 2 * K.card ≤ Fintype.card U) (pos : 0 < Fintype.card U)
    (past : ∀ σ τ : Equiv.Perm U, (∀ z ∈ K, τ z = σ z) → P σ → P τ ∧ s τ = s σ)
    (size : ∀ σ, ((s σ).card : ℝ) ≤ B) :
    cnt (fun σ => P σ ∧ σ x ∈ s σ) ≤ cnt P * (2 * B / Fintype.card U) := by
  have p : (0:ℝ) < Fintype.card U := by exact_mod_cast pos
  have h : 2 * (K.card:ℝ) ≤ Fintype.card U := by exact_mod_cast small
  have h₁ := swap_count P K x s hx past size
  rw [←mul_div_assoc,le_div_iff₀ p]
  have h₂ := mul_le_mul_of_nonneg_left h
    (show 0 ≤ cnt (fun σ => P σ ∧ σ x ∈ s σ) by unfold cnt;positivity)
  linarith only [h₁,h₂]

def allHit (Q : I → Equiv.Perm U → Prop) (S : Finset I) (σ : Equiv.Perm U) : Prop :=
  ∀ i ∈ S, Q i σ

lemma trials (A : Finset I) (Q : I → Equiv.Perm U → Prop) {r : ℕ} {b : ℝ}
    (b0 : 0 ≤ b)
    (step : ∀ S ⊆ A, S.card < r → ∀ i ∈ A, i ∉ S →
      cnt (fun σ => allHit Q S σ ∧ Q i σ) ≤ cnt (allHit Q S) * b)
    (S : Finset I) (sub : S ⊆ A) (c : S.card ≤ r) :
    cnt (allHit Q S) ≤ space U * b ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have e : allHit Q ∅ = (fun _ => True) := by funext σ; simp [allHit]
    rw [e]
    simp [cnt,space]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at c ⊢
    obtain ⟨ia,s⟩ := insert_subset_iff.mp sub
    have e : allHit Q (insert i S) = (fun σ => allHit Q S σ ∧ Q i σ) := by
      funext σ; simp [allHit,and_comm]
    rw [e,pow_succ,←mul_assoc]
    exact (step S s c i ia hi).trans (mul_le_mul_of_nonneg_right (ih s (by omega)) b0)

lemma subset_bound (A : Finset U) (B : Finset U) (s : 2 * A.card ≤ Fintype.card U)
    (p : 0 < Fintype.card U) :
    cnt (fun σ : Equiv.Perm U => ∀ x ∈ A, σ x ∈ B) ≤
      space U * (2 * (B.card:ℝ) / Fintype.card U) ^ A.card := by
  let Q := fun (x : U) (σ : Equiv.Perm U) => σ x ∈ B
  apply trials A Q (r:=A.card) (by positivity) _ A (Subset.refl _) le_rfl
  intro S hS _ x _ hx
  apply swap_bound (allHit Q S) S x (fun _ => B) hx
    (le_trans (Nat.mul_le_mul_left _ (card_le_card hS)) s) p _ (fun _ => le_rfl)
  intro σ τ eq h
  refine ⟨?_,rfl⟩
  intro y hy
  change τ y ∈ B
  rw [eq y hy]
  exact h y hy


/- Factorial moments: to suppress polynomially many failure events it
   suffices to expose just q distinct trials at a time. -/
def tooMany (A : Finset I) (Q : I → Equiv.Perm U → Prop) (L : ℝ) (σ : Equiv.Perm U) : Prop :=
  L < ((A.filter fun i => Q i σ).card:ℝ)

lemma moment (A : Finset I) (Q : I → Equiv.Perm U → Prop) (r : ℕ) (L : ℝ) {b : ℝ}
    (b0 : 0 ≤ b) (rL : 2 * (r:ℝ) ≤ L)
    (joint : ∀ S ⊆ A, S.card = r → cnt (allHit Q S) ≤ space U * b ^ r) :
    cnt (tooMany A Q L) * (L/2)^r ≤ space U * ((A.card:ℝ) * b)^r := by
  let B := fun σ : Equiv.Perm U => A.filter fun i => Q i σ
  let E := univ.filter (tooMany A Q L)
  let Γ := E.sigma fun σ => (B σ).powersetCard r
  let Λ := (A.powersetCard r).sigma fun S => univ.filter (allHit Q S)
  have keys : Γ.card ≤ Λ.card := by
    let f : (Σ _ : Equiv.Perm U, Finset I) → Σ _ : Finset I, Equiv.Perm U :=
      fun p => ⟨p.2,p.1⟩
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨σ,S⟩ h
      obtain ⟨ha,hc⟩ := mem_powersetCard.mp (mem_sigma.mp h).2
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr
        ⟨ha.trans (filter_subset _ _),hc⟩,mem_filter.mpr
        ⟨mem_univ _,fun i hi => (mem_filter.mp (ha hi)).2⟩⟩
    · rintro ⟨σ,S⟩ _ ⟨τ,T⟩ _ eq
      exact congrArg (fun e : Σ _ : Finset I, Equiv.Perm U =>
        (⟨e.2,e.1⟩ : Σ _ : Equiv.Perm U, Finset I)) eq
  have fp : (0:ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have pp : 0 ≤ space U * b ^ r := by
    unfold space
    positivity
  apply (div_le_div_iff_of_pos_right fp).mp
  calc
    cnt (tooMany A Q L) * (L / 2) ^ r / (r.factorial:ℝ) =
        ∑ _ ∈ E, (L / 2)^r / (r.factorial:ℝ) := by
          rw [sum_const,nsmul_eq_mul,mul_div_assoc];rfl
    _ ≤ ∑ σ ∈ E, (((B σ).card.choose r):ℝ) := by
      apply sum_le_sum
      intro σ hσ
      have h : L < ((B σ).card:ℝ) := (mem_filter.mp hσ).2
      refine le_trans ?_ (Nat.pow_le_choose r _)
      have lp : 0 ≤ L := le_trans (by positivity) rL
      have e : r ≤ (B σ).card + 1 := by
        have z : (r : ℝ) ≤ (B σ).card := by linarith
        exact (show r ≤ (B σ).card by exact_mod_cast z).trans (Nat.le_succ _)
      rw [Nat.cast_sub e,Nat.cast_add,Nat.cast_one]
      gcongr
      linarith
    _ = (Γ.card : ℝ) := by simp [Γ,card_sigma]
    _ ≤ (Λ.card : ℝ) := by exact_mod_cast keys
    _ = ∑ S ∈ A.powersetCard r, cnt (allHit Q S) := by simp [Λ,cnt,card_sigma]
    _ ≤ ∑ _ ∈ A.powersetCard r, space U * b ^ r := by
      apply sum_le_sum
      intro S h
      exact joint S (mem_powersetCard.mp h).1 (mem_powersetCard.mp h).2
    _ = (A.card.choose r:ℝ) * (space U * b ^ r) := by
      rw [sum_const,nsmul_eq_mul,card_powersetCard]
    _ ≤ ((A.card:ℝ)^r / (r.factorial:ℝ)) * (space U * b ^ r) :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div r A.card) pp
    _ = _ := by rw [mul_pow]; ring

lemma tail (A : Finset I) (Q : I → Equiv.Perm U → Prop) (r : ℕ) (L : ℝ)
    {b d : ℝ} (b0 : 0 ≤ b) (p : 0 < L) (rL : 2 * (r:ℝ) ≤ L)
    (fit : 2 * ((A.card:ℝ) * b) ≤ d * L)
    (joint : ∀ S ⊆ A, S.card = r → cnt (allHit Q S) ≤ space U * b ^ r) :
    cnt (tooMany A Q L) ≤ space U * d ^ r := by
  have h := moment A Q r L b0 rL joint
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < (L/2) ^ r by positivity)).mp
  refine h.trans ?_
  rw [mul_assoc, ← mul_pow]
  have hp : 0 ≤ space U := by unfold space; positivity
  apply mul_le_mul_of_nonneg_left _ hp
  apply pow_le_pow_left₀ (by positivity)
  linarith only [fit]

lemma overlap (A B : Finset U) (r : ℕ) (L : ℝ) {d : ℝ}
    (p : 0 < L) (rL : 2 * (r:ℝ) ≤ L)
    (fit : 4 * (A.card:ℝ) * B.card ≤ d * L * Fintype.card U)
    (room : 2*r ≤ Fintype.card U) (size : 0 < Fintype.card U) :
    cnt (fun σ : Equiv.Perm U => L < ((A.filter fun x => σ x ∈ B).card:ℝ)) ≤
      space U * d ^ r := by
  let Q := fun (x : U) (σ : Equiv.Perm U) => σ x ∈ B
  have eq : (fun σ : Equiv.Perm U => L < ((A.filter fun x => σ x ∈ B).card:ℝ))
      = tooMany A Q L := by
    funext σ
    unfold tooMany Q
    congr 4
  rw [eq]
  apply tail A Q r L (b:=2*(B.card:ℝ)/Fintype.card U) (by positivity) p rL
  · rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by exact_mod_cast size :
      (0:ℝ) < Fintype.card U)]
    linarith only [fit]
  · intro S _ hc
    rw [← hc]
    exact subset_bound S B (by omega) size

lemma union_tail (A : Finset I) {q : ℕ} (hq : 1600 ≤ q)
    (bound : A.card ≤ q ^ 1500) (P : Equiv.Perm U → Prop)
    (Q : I → Equiv.Perm U → Prop) (cover : ∀ σ, ¬ P σ → ∃ i ∈ A, Q i σ)
    (point : ∀ i ∈ A, cnt (Q i) ≤ space U * ((1:ℝ)/q)^q) :
    fail P ≤ 1/100 := by
  apply fail_le
  have hq' : (100:ℝ) ≤ q := by exact_mod_cast (show 100 ≤ q by omega)
  have hp : 0 < (q:ℝ) := by linarith only [hq']
  refine (cnt_union A _ Q cover point).trans ?_
  rw [one_div,inv_pow,mul_left_comm]
  have e : (A.card:ℝ) * ((q:ℝ)^q)⁻¹ ≤ 1/100 := by
    rw [←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    calc
      (A.card:ℝ)*100 ≤ (q:ℝ)^1500 * q := by gcongr;exact_mod_cast bound
      _ = (q:ℝ) ^ (1500+1:ℕ) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith only [hq']) (by omega)
  exact mul_le_mul_of_nonneg_left e (by unfold space; positivity)

end
end PL567.Position
end

section
/- Counting rare intersections of two fibres, and of two full neighbourhoods.
   Exponents are deliberately rounded away from all thresholds. -/
namespace PL567.Position
open Finset Filter Scale
open scoped Classical
noncomputable section
variable {U V : Type} [Fintype U]

lemma overlapP (A B : U → Prop) {q : ℕ} (L : ℝ)
    (rL : 2 * (q:ℝ) ≤ L)
    (fit : 4 * ((univ.filter A).card:ℝ) * (univ.filter B).card ≤
      (1/(q:ℝ)) * L * (N q:ℝ))
    (size : Fintype.card U = N q) (hq : 1600 ≤ q) :
    cnt (fun σ : Equiv.Perm U => L < ((univ.filter fun x => A x ∧ B (σ x)).card:ℝ)) ≤
      space U * (1/(q:ℝ)) ^ q := by
  have eq : (fun σ : Equiv.Perm U => L < ((univ.filter fun x => A x ∧ B (σ x)).card:ℝ)) =
      (fun σ : Equiv.Perm U => L < (((univ.filter A).filter fun x => σ x ∈ univ.filter B).card:ℝ)) := by
    funext σ
    congr 3
    ext; simp
  rw [eq]
  have hp : 0 < q := by omega
  apply overlap _ _ _ _ (lt_of_lt_of_le (by positivity) rL) rL (by rwa [size])
  · rw [size,N_eq]
    calc
      _ ≤ q * q := Nat.mul_le_mul_right _ (by omega)
      _ = q^2 := (sq _).symm
      _ ≤ _ := Nat.pow_le_pow_right hp (by decide)
  · rw [size,N_eq]; positivity

lemma preimage_bound (π : U → V) (S : Finset V) {m : ℕ}
    (hπ : ∀ z, (univ.filter fun x => π x = z).card = m) :
    (univ.filter fun x => π x ∈ S).card ≤ S.card * m := by
  let F := fun z => univ.filter fun x => π x = z
  have e : (univ.filter fun x => π x ∈ S) = S.biUnion F := by
    ext x; simp [F]
  rw [e]
  apply card_biUnion_le.trans
  simp [F,hπ]

lemma F_bound [Fintype V] (p : Frame U V) {q : ℕ} (h : p.Profile q) (hq : 1 ≤ q) (z : V) :
    ((univ.filter (p.F z)).card:ℝ) ≤ (q:ℝ)^362 := by
  let S := univ.filter (p.P.Adj z)
  have eq : univ.filter (p.F z) = (univ.filter fun x => p.label x ∈ S) := by
    ext; simp [Frame.F,S]
  have ds : (S.card:ℝ) ≤ (q:ℝ)^290 := by
    apply (h.degree z).trans
    rw [D0_eq hq,←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
    norm_num
  rw [eq]
  calc
    _ ≤ (S.card:ℝ) * M q := by exact_mod_cast preimage_bound _ _ h.fiber
    _ ≤ (q:ℝ)^290 * M q := by gcongr
    _ = _ := by rw [M_eq,Nat.cast_pow,←pow_add]

lemma h_lower {q : ℕ} (hq : 1600 ≤ q) : (q:ℝ)^329 ≤ (h q:ℝ) / q := by
  have h₂ : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have h₁ : (1:ℝ) ≤ q := by linarith
  have hp : (0:ℝ) < q := by linarith
  have h₃ : (q:ℝ)^335 ≤ (t q:ℝ) := by
    apply le_trans _ (x_le q)
    rw [x,←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num [eta])
  have h₄ : ((q:ℝ)^330) ≤ (t q:ℝ)/(q:ℝ)^5 := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [←pow_add]
    exact h₃
  rw [le_div_iff₀ hp, ←pow_succ]
  exact_mod_cast (Nat.le_floor (show ((q ^ (329+1) : ℕ) : ℝ) ≤ _ by
    rw [Nat.cast_pow];exact h₄))

theorem thin : ∀ᶠ q : ℕ in atTop, ∀ {U V : Type} [Fintype U] [Fintype V]
    (π : U → V) (O : U → U → Prop), Fintype.card U = N q → Fintype.card V = n q →
    (∀ z, (univ.filter fun x => π x = z).card = M q) → Sparse O q →
    fail (Thin π O q) ≤ 1/100 := by
  filter_upwards [eventually_ge_atTop 1600] with q hq
  intro U V _ _ π O u v hπ hO
  have hp : 0 < q := by omega
  have hp' : (4:ℝ) ≤ q := by exact_mod_cast (show 4 ≤ q by omega)
  have h₁ : (1:ℝ) ≤ q := by linarith
  let L := (M q:ℝ)/(q:ℝ)^9
  let Q := fun (i : V × U) (σ : Equiv.Perm U) =>
    L < ((univ.filter fun x => π x = i.1 ∧ O i.2 (σ x)).card:ℝ)
  apply union_tail (univ : Finset (V × U)) hq _ _ Q
  · intro σ bad
    unfold Thin at bad
    push Not at bad
    obtain ⟨z,w,e⟩ := bad
    exact ⟨(z,w),mem_univ _,e⟩
  · rintro ⟨z,w⟩ _
    apply overlapP (fun x => π x = z) (O w) _ _ _ u hq
    · unfold L
      rw [M_eq,Nat.cast_pow,le_div_iff₀ (by positivity)]
      calc
        _ ≤ (q:ℝ)*q*(q:ℝ)^9 := by gcongr; linarith
        _ = (q:ℝ)^11 := by rw [←sq,←pow_add]
        _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)
    · rw [hπ]
      refine (mul_le_mul_of_nonneg_left (hO w) (by positivity : 0 ≤ 4*(M q:ℝ))).trans ?_
      have h₃ : (4:ℝ) ≤ (q:ℝ)^3 := hp'.trans (le_self_pow₀ h₁ (by decide))
      unfold L
      calc
        _ ≤ (q:ℝ)^3 * M q * ((N q:ℝ)/(q:ℝ)^13) := by gcongr
        _ = _ := by field_simp
  · rw [card_univ,Fintype.card_prod,v,u,n,N_eq,←pow_add]
    exact Nat.pow_le_pow_right hp (by decide)

theorem meet : ∀ᶠ q : ℕ in atTop, ∀ {U V : Type} [Fintype U] [Fintype V]
    (p p' : Frame U V), Fintype.card U = N q → Fintype.card V = n q →
    p.Profile q → p'.Profile q → fail (Meet p p' q) ≤ 1/100 := by
  filter_upwards [eventually_ge_atTop 1600] with q hq
  intro U V _ _ p p' u v a b
  have hp : 0 < q := by omega
  have hp' : (4:ℝ) ≤ q := by exact_mod_cast (show 4 ≤ q by omega)
  have h₁ : (1:ℝ) ≤ q := by linarith
  let L := (h q:ℝ)/(q:ℝ)
  let Q := fun (i : V × V) (σ : Equiv.Perm U) =>
    L < ((univ.filter fun x => p.F i.1 x ∧ p'.F i.2 (σ x)).card:ℝ)
  apply union_tail (univ : Finset (V × V)) hq _ _ Q
  · intro σ bad
    unfold Meet at bad
    push Not at bad
    obtain ⟨z,w,e⟩ := bad
    exact ⟨(z,w),mem_univ _,e⟩
  · rintro ⟨z,w⟩ _
    apply overlapP (p.F z) (p'.F w) _ _ _ u hq
    · apply le_trans _ (h_lower hq)
      calc
        _ ≤ (q:ℝ)*q := by gcongr;linarith
        _ = (q:ℝ)^2 := (sq _).symm
        _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)
    · rw [N_eq,Nat.cast_pow]
      calc
        _ ≤ (q:ℝ)*(q:ℝ)^362*(q:ℝ)^362 := by gcongr;exact F_bound _ a hp _;exact F_bound _ b hp _
        _ = (q:ℝ)^725 := by rw [←pow_succ',←pow_add]
        _ ≤ (q:ℝ)^1000 := pow_le_pow_right₀ h₁ (by decide)
        _ = 1/(q:ℝ)*(q:ℝ)^329*(q:ℝ)^672 := by field_simp
        _ ≤ _ := by gcongr;exact h_lower hq
  · rw [card_univ,Fintype.card_prod,v,n,←pow_add]
    exact Nat.pow_le_pow_right hp (by decide)

end
end PL567.Position
end

section
/- Lemma 6.1(1). Count two unions of floor(t/3) fibres, then a t-set inside
   the first union whose images must lie in the second. -/
namespace PL567.Position
open Finset Filter Scale
open scoped Classical
noncomputable section

lemma choose_bound (m k : ℕ) : (m.choose k:ℝ) ≤ (3 * (m:ℝ) / k) ^ k := by
  by_cases h : k ≤ m
  · have s := sum_le_sum_of_subset_of_nonneg (show {k} ⊆ range (k+1) by simp)
      (f:=fun i => (m.choose i:ℝ)) (by intros;positivity)
    rw [sum_singleton] at s
    apply (s.trans (Real.sum_choose_le_exp_pow h)).trans
    rw [div_mul_eq_mul_div]
    gcongr
    exact Real.exp_one_lt_three.le
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
    positivity

lemma label_bound {q l : ℕ} (hq : 1600 ≤ q) (e : l = t q / 3) :
    (q:ℝ)^335 ≤ 6 * (l:ℝ) ∧ (l:ℝ) ≤ (t q:ℝ) ∧ (t q:ℝ) ≤ (q:ℝ)^337 := by
  have hp : 1 ≤ q := by omega
  have h₁ : (1:ℝ) ≤ q := by exact_mod_cast hp
  have ht : q ≤ t q := by exact_mod_cast (x_ge_q hp).trans (x_le q)
  refine ⟨?_,by exact_mod_cast (show l ≤ t q by omega),?_⟩
  · calc
      (q:ℝ)^335 ≤ x q := by
        rw [x,←Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num [eta])
      _ ≤ (t q:ℝ) := x_le q
      _ ≤ 6 * (l:ℝ) := by exact_mod_cast (show t q ≤ 6*l by omega)
  · have hx : x q ≤ (q:ℝ)^336 := by
      rw [x,←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num [eta])
    calc
      (t q:ℝ) ≤ 2 * x q := t_le_two hp
      _ ≤ (q:ℝ)*(q:ℝ)^336 := mul_le_mul (by exact_mod_cast (show 2 ≤ q by omega)) hx
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
      _ = (q:ℝ)^337 := (pow_succ' _ _).symm

lemma label_factor {q l : ℕ} (hq : 1600 ≤ q) (e : l = t q / 3) :
    ((n q).choose l:ℝ)^2 ≤ (q:ℝ)^(178 * t q) ∧
    ((l*M q).choose (t q):ℝ) ≤ (q:ℝ)^(73 * t q) ∧
    (2*((l*M q:ℕ):ℝ)/(N q:ℝ))^(t q) ≤ 1 / (q:ℝ)^(262 * t q) := by
  have hp : 1 ≤ q := by omega
  have ht : q ≤ t q := by exact_mod_cast (x_ge_q hp).trans (x_le q)
  have h₁ : (1:ℝ) ≤ q := by exact_mod_cast hp
  have h₁₈ : (18:ℝ) ≤ q := by exact_mod_cast (show 18 ≤ q by omega)
  have pl : 0 < l := by omega
  have pt : 0 < t q := by omega
  obtain ⟨lb,lt,tb⟩ := label_bound hq e
  refine ⟨?_,?_,?_⟩
  · have r : 3*(n q:ℝ)/l ≤ (q:ℝ)^266 := by
      rw [div_le_iff₀ (by positivity),n,Nat.cast_pow]
      apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 6 by norm_num)).mp
      calc
        6 * (3 * (q:ℝ)^600) = 18 * (q:ℝ)^600 := by ring
        _ ≤ (q:ℝ)*(q:ℝ)^600 := by gcongr
        _ = (q:ℝ)^266 * (q:ℝ)^335 := by rw [←pow_add,←pow_succ']
        _ ≤ (q:ℝ)^266 * (6 * (l:ℝ)) := by gcongr
        _ = _ := by ring
    calc
      _ ≤ ((3*(n q:ℝ)/l)^l)^2 := pow_le_pow_left₀ (by positivity) (choose_bound _ _) _
      _ ≤ (((q:ℝ)^266)^l)^2 := by gcongr
      _ ≤ _ := by rw [←pow_mul,←pow_mul];exact pow_le_pow_right₀ h₁ (by omega)
  · refine (choose_bound _ _).trans ?_
    rw [pow_mul (q:ℝ) 73]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (by positivity),M_eq,Nat.cast_mul,Nat.cast_pow]
    calc
      _ ≤ (q:ℝ)*((t q:ℝ)*(q:ℝ)^72) := by gcongr;linarith
      _ = _ := by rw [mul_left_comm,mul_comm (t q:ℝ),←pow_succ']
  · rw [pow_mul (q:ℝ) 262,←one_div_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [N_eq,M_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ (q:ℝ) * ((q:ℝ)^337 * (q:ℝ)^72) * (q:ℝ)^262 := by gcongr;linarith;exact lt.trans tb
      _ = _ := by rw [←pow_add,←pow_succ',←pow_add]

lemma label_prob {q l : ℕ} (hq : 1600 ≤ q) (e : l = t q / 3) :
    ((n q).choose l:ℝ)^2 * (((l*M q).choose (t q):ℝ) *
      (2*((l*M q:ℕ):ℝ)/(N q:ℝ))^(t q)) ≤ 1/100 := by
  have hp : 1 ≤ q := by omega
  have ht : q ≤ t q := by exact_mod_cast (x_ge_q hp).trans (x_le q)
  have h₁ : (1:ℝ) ≤ q := by exact_mod_cast hp
  obtain ⟨h₀,h₂,h₃⟩ := label_factor hq e
  calc
    _ ≤ (q:ℝ)^(178 * t q) * ((q:ℝ)^(73 * t q) * (1 / (q:ℝ)^(262 * t q))) := by gcongr
    _ ≤ _ := by
      rw [←mul_assoc,←pow_add,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity)
        (by norm_num),one_mul]
      calc
        _ ≤ (q:ℝ)^(178 * t q + 73 * t q) * q := by gcongr;exact_mod_cast (show 100 ≤ q by omega)
        _ = (q:ℝ)^(178 * t q + 73 * t q + 1) := (pow_succ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ h₁ (by omega)

theorem uniform : ∀ᶠ q : ℕ in atTop, ∀ {U V : Type} [Fintype U] [Fintype V]
    (π π' : U → V), Fintype.card U = N q → Fintype.card V = n q →
    (∀ z, (univ.filter fun x => π x = z).card = M q) →
    (∀ z, (univ.filter fun x => π' x = z).card = M q) →
    fail (Uniform π π' q) ≤ 1/100 := by
  filter_upwards [eventually_ge_atTop 1600] with q hq
  intro U V _ _ π π' u v hπ hπ'
  let l := t q / 3
  let J := (univ : Finset V).powersetCard l
  let F := fun (f : U → V) (s : Finset V) => univ.filter fun x => f x ∈ s
  let Q := fun (i : Finset V × Finset V) (σ : Equiv.Perm U) =>
    ∃ T ∈ (F π i.1).powersetCard (t q), ∀ x ∈ T, σ x ∈ F π' i.2
  let R := (2*((l*M q:ℕ):ℝ)/(N q:ℝ))^(t q)
  have hp : 1 ≤ q := by omega
  have hu : 0 < Fintype.card U := by rw [u,N_eq]; positivity
  obtain ⟨_,lt,tb⟩ := label_bound (l:=l) hq rfl
  have tl : t q ≤ q^337 := by exact_mod_cast tb
  have lv : l ≤ Fintype.card V := by
    rw [v,n]
    exact ((Nat.div_le_self _ _).trans tl).trans (Nat.pow_le_pow_right hp (by decide))
  have room : 2*t q ≤ Fintype.card U := by
    rw [u,N_eq]
    calc
      _ ≤ q*q^337 := Nat.mul_le_mul (by omega) tl
      _ = q^338 := (pow_succ' _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right hp (by decide)
  have cover : ∀ σ, ¬ Uniform π π' q σ → ∃ i ∈ J ×ˢ J, Q i σ := by
    intro σ bad
    unfold Uniform at bad
    push Not at bad
    obtain ⟨T,hT,ha,hb⟩ := bad
    obtain ⟨A,sa,ca⟩ := Finset.exists_superset_card_eq
      (show (T.image π).card ≤ l by unfold l;omega) lv
    obtain ⟨B,sb,cb⟩ := Finset.exists_superset_card_eq
      (show (T.image (π' ∘ σ)).card ≤ l by unfold l;omega) lv
    refine ⟨(A,B),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ca⟩,
      mem_powersetCard.mpr ⟨subset_univ _,cb⟩⟩,T,mem_powersetCard.mpr ⟨?_,hT⟩,?_⟩
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,sa (mem_image_of_mem _ hx)⟩
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,sb (mem_image_of_mem _ hx)⟩
  have space0 : 0 ≤ space U := by unfold space;positivity
  have point : ∀ i ∈ J ×ˢ J, cnt (Q i) ≤
      ((l*M q).choose (t q):ℝ) * (space U * R) := by
    rintro ⟨A,B⟩ hi
    obtain ⟨a,b⟩ := mem_product.mp hi
    have asz : (F π A).card ≤ l*M q := by
      simpa only [(mem_powersetCard.mp a).2] using preimage_bound π A hπ
    have bsz : (F π' B).card ≤ l*M q := by
      simpa only [(mem_powersetCard.mp b).2] using preimage_bound π' B hπ'
    let W := fun (T : Finset U) (σ : Equiv.Perm U) => ∀ x ∈ T, σ x ∈ F π' B
    have w : ∀ T ∈ (F π A).powersetCard (t q), cnt (W T) ≤ space U * R := by
      intro T h
      have tc := (mem_powersetCard.mp h).2
      refine (subset_bound T (F π' B) (by rwa [tc]) hu).trans ?_
      unfold R
      rw [tc,u]
      gcongr
    refine (cnt_union _ _ W (fun _ h => h) w).trans ?_
    rw [card_powersetCard]
    apply mul_le_mul_of_nonneg_right _ (by unfold R;positivity)
    exact_mod_cast Nat.choose_le_choose _ asz
  apply fail_le
  refine (cnt_union _ _ Q cover point).trans ?_
  rw [card_product,show J.card = (n q).choose l by rw [show J = _ from rfl,
    card_powersetCard,card_univ,v],Nat.cast_mul,←sq]
  rw [mul_left_comm _ (space U) R,mul_left_comm _ (space U)]
  exact mul_le_mul_of_nonneg_left (label_prob hq rfl) space0

end
end PL567.Position
end

section
/- Lemma 6.1(4): a joint estimate for any q distinct lifted copies.
   A declared hit always admits a witness with a fresh endpoint: if one
   endpoint is the common centre, interchange the two endpoints. -/
namespace PL567.Position
open Finset Filter Scale
open scoped Classical
noncomputable section

variable {U : Type} [Fintype U] {q D : ℕ}

lemma starStep (S : Finset (Finset U)) (O : U → U → Prop) (c : U)
    (size : Fintype.card U = N q) (hq : 1600 ≤ q)
    (sym : ∀ ⦃x y⦄, O x y → O y x) (sp : Sparse O q)
    (num : ∀ T ∈ S, T.card ≤ q ∧ c ∈ T)
    (sep : ∀ T ∈ S, ∀ T' ∈ S, T ≠ T' → ∀ x ∈ T, x ∈ T' → x = c)
    (A : Finset (Finset U)) (sub : A ⊆ S) (small : A.card < q)
    (T : Finset U) (ht : T ∈ S) (fresh : T ∉ A) :
    let Q := fun (t : Finset U) (σ : Equiv.Perm U) => Hit O σ t
    cnt (fun σ => allHit Q A σ ∧ Q T σ) ≤ cnt (allHit Q A) * (2 / (q:ℝ)^11) := by
  intro Q
  let P := allHit Q A
  let I := (T ×ˢ T).filter fun a => a.1 ≠ c ∧ a.1 ≠ a.2
  let R := fun (i : U × U) (σ : Equiv.Perm U) => P σ ∧ σ i.1 ∈ univ.filter (O (σ i.2))
  have hp : 0 < q := by omega
  have hn : 0 < N q := by rw [N_eq];positivity
  have hi : (I.card:ℝ) ≤ (q:ℝ)^2 := by
    exact_mod_cast (calc
      I.card ≤ (T ×ˢ T).card := card_filter_le _ _
      _ = T.card * T.card := card_product _ _
      _ ≤ q^2 := by rw [sq];exact Nat.mul_le_mul (num T ht).1 (num T ht).1)
  have cover : ∀ σ, P σ ∧ Q T σ → ∃ i ∈ I, R i σ := by
    rintro σ ⟨ok,x,hx,y,hy,xy,e⟩
    by_cases h : x = c
    · have yc := xy.symm.trans_eq h
      exact ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,yc,xy.symm⟩,
        ok,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    · exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h,xy⟩,
        ok,mem_filter.mpr ⟨mem_univ _,sym e⟩⟩
  have bound : ∀ i ∈ I, cnt (R i) ≤ cnt P * (2 * ((N q:ℝ)/(q:ℝ)^13) / Fintype.card U) := by
    rintro ⟨x,y⟩ i
    obtain ⟨inT,xc,xy⟩ := mem_filter.mp i
    let K := insert y (A.biUnion id)
    have xk : x ∉ K := by
      intro h
      rcases mem_insert.mp h with e|h
      · exact xy e
      obtain ⟨T',h',e⟩ := mem_biUnion.mp h
      exact xc (sep T ht T' (sub h') (by rintro rfl;contradiction) x
        (mem_product.mp inT).1 e)
    have room : 2 * K.card ≤ Fintype.card U := by
      rw [size,N_eq]
      have k₀ : (A.biUnion id).card ≤ q*q := by
        apply card_biUnion_le.trans
        calc
          _ ≤ ∑ _ ∈ A, q := sum_le_sum fun Z hZ => (num Z (sub hZ)).1
          _ = A.card*q := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ small.le
      have k₁ : K.card ≤ q*q + 1 := (card_insert_le _ _).trans (by omega)
      have k₂ : 1 ≤ q*q := by simpa using Nat.mul_le_mul hp hp
      calc
        _ ≤ 4 * (q*q) := by omega
        _ ≤ q * (q*q) := Nat.mul_le_mul_right _ (by omega)
        _ = q^3 := by ring
        _ ≤ _ := Nat.pow_le_pow_right hp (by decide)
    apply swap_bound P K x (fun σ => univ.filter (O (σ y))) xk room (size.symm ▸ hn) _
      (fun σ => sp (σ y))
    intro σ τ agrees ok
    refine ⟨?_,by rw [agrees y (mem_insert_self _ _)]⟩
    intro Z hz
    obtain ⟨a,ha,b,hb,ab,edge⟩ := ok Z hz
    have hza : a ∈ K := mem_insert_of_mem (mem_biUnion.mpr ⟨Z,hz,ha⟩)
    have hzb : b ∈ K := mem_insert_of_mem (mem_biUnion.mpr ⟨Z,hz,hb⟩)
    exact ⟨a,ha,b,hb,ab,by rwa [agrees a hza,agrees b hzb]⟩
  refine (cnt_union I _ R cover bound).trans ?_
  have pc : 0 ≤ cnt P := by unfold cnt;positivity
  rw [size]
  calc
    _ ≤ (q:ℝ)^2 * (cnt P * (2 * ((N q:ℝ)/(q:ℝ)^13) / N q)) := by gcongr
    _ = _ := by change _ = cnt P * _; field_simp

lemma weight_lower (hq : 1600 ≤ q) (pd : 1 ≤ D) (dle : D ≤ q) :
    2 * (q:ℝ) ≤ weight q D / (q:ℝ) := by
  have hp : 0 < q := by omega
  have dp : 0 < D := pd
  have hp' : (0:ℝ) < q := by positivity
  have h₂ : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  unfold weight activation d
  rw [le_div_iff₀ hp',le_div_iff₀ (by positivity),←Real.rpow_mul_natCast hp'.le,
    ←Real.rpow_add hp']
  calc
    _ ≤ (q:ℝ)*q*q*q := by gcongr
    _ = (q:ℝ)^4 := by ring
    _ ≤ _ := by
      rw [←Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      norm_num [a,eta,gamma]

theorem clean (C : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ {U : Type} [Fintype U]
    (H : Finset (Finset (Finset U))) (O : U → U → Prop) (D : ℕ),
    Fintype.card U = N q → 1 ≤ D → D ≤ q → Stars H C q D →
    (∀ ⦃x y⦄, O x y → O y x) → Sparse O q → fail (Clean H O q D) ≤ 1/100 := by
  filter_upwards [eventually_ge_atTop 1600,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (4*C))] with q hq hC
  intro U _ H O D size pd dle stars sym sp
  let Q := fun (t : Finset U) (σ : Equiv.Perm U) => Hit O σ t
  let L := weight q D / (q:ℝ)
  have hp : 0 < q := by omega
  have rL : 2*(q:ℝ) ≤ L := weight_lower hq pd dle
  have p : 0 < L := lt_of_lt_of_le (by positivity) rL
  apply union_tail H hq (stars.1.trans (Nat.pow_le_pow_right hp (by decide))) _
    (fun S => tooMany S Q L)
  · intro σ bad
    unfold Clean at bad
    push Not at bad
    obtain ⟨S,hS,e⟩ := bad
    exact ⟨S,hS,e⟩
  intro S hS
  obtain ⟨nb,c,num,sep⟩ := stars.2 S hS
  apply tail S Q q L (b:=2/(q:ℝ)^11) (by positivity) p rL
  · have h₉ : 4*C ≤ (q:ℝ)^9 := le_trans hC (le_self_pow₀
      (by exact_mod_cast (show 1 ≤ q by omega)) (by decide))
    have wt : 0 ≤ weight q D := (div_pos_iff_of_pos_right
      (show 0 < (q:ℝ) by positivity)).mp p |>.le
    calc
      _ ≤ 2 * ((C * weight q D) * (2 / (q:ℝ)^11)) := by gcongr
      _ = (4*C)*weight q D / (q:ℝ)^11 := by ring
      _ ≤ (q:ℝ)^9*weight q D / (q:ℝ)^11 := by gcongr
      _ = _ := by unfold L;field_simp
  · intro A sub ac
    have tr := trials S Q (r:=q) (b:=2/(q:ℝ)^11) (by positivity)
      (starStep S O c size hq sym sp num sep) A sub ac.le
    rwa [ac] at tr

end
end PL567.Position
end

section
/- Pair two independent valid constructions and an independent uniform
   relative permutation. Conditioning on a fixed permutation is used only
   for the distinct-label and common-label input estimates. -/
namespace PL567.Position
open Filter Scale
open scoped Classical
noncomputable section

variable {U V I : Type} [Fintype U] [Fintype I]

def Good (q : ℕ) (p : I → Frame U V) (O : I → U → U → Prop)
    (H : I → Finset (Finset (Finset U))) (D : ℕ)
    (A B : I → I → Equiv.Perm U → Prop) (i j : I) (σ : Equiv.Perm U) : Prop :=
  Uniform (p i).label (p j).label q σ ∧
  Thin (p i).label (O j) q σ ∧ Meet (p i) (p j) q σ ∧
  Clean (H i) (O j) q D σ ∧ A i j σ ∧ B i j σ

lemma fail_and (P R : Equiv.Perm U → Prop) :
    fail (fun σ => P σ ∧ R σ) ≤ fail P + fail R := by
  let M := Law.uniform (Equiv.Perm U)
  have eq (F : Equiv.Perm U → Prop) : fail F = M.P (fun σ => ¬F σ) :=
    (Law.P_uniform _ _).symm
  rw [eq,eq,eq]
  exact le_trans (Law.P_mono fun σ h => not_and_or.mp h) (M.P_or _ _)

lemma fail_condition (μ : Law I) (P R : I → Equiv.Perm U → Prop)
    (bad : ∀ σ, μ.P (fun i => P i σ ∧ ¬R i σ) ≤ 1/10) :
    μ.E (fun i => fail (fun σ => P i σ → R i σ)) ≤ 1/10 := by
  let M := Law.uniform (Equiv.Perm U)
  have eq (i : I) : fail (fun σ => P i σ → R i σ) =
      M.P (fun σ => P i σ ∧ ¬R i σ) := by
    unfold fail cnt M
    rw [← Law.P_uniform]
    exact Law.P_congr fun σ => not_imp
  simp_rw [eq]
  have flipP (F : I → Equiv.Perm U → Prop) :
      μ.E (fun i => M.P (F i)) = M.E (fun σ => μ.P (fun i => F i σ)) :=
    Law.E_comm μ M (fun i σ => if F i σ then 1 else 0)
  rw [flipP (fun i σ => P i σ ∧ ¬R i σ)]
  exact (Law.E_mono (D:=M) (g:=fun _ => 1/10) bad).trans (M.E_const _).le

lemma one_side (μ : Law I) (P Q R S A B : I → Equiv.Perm U → Prop)
    (p : ∀ i, fail (P i) ≤ 1/100) (q : ∀ i, fail (Q i) ≤ 1/100)
    (r : ∀ i, fail (R i) ≤ 1/100) (s : ∀ i, fail (S i) ≤ 1/100)
    (a : ∀ σ, μ.P (fun i => Q i σ ∧ ¬A i σ) ≤ 1/10)
    (b : ∀ σ, μ.P (fun i => R i σ ∧ ¬B i σ) ≤ 1/10) :
    μ.E (fun i => fail (fun σ =>
      P i σ ∧ Q i σ ∧ R i σ ∧ S i σ ∧ A i σ ∧ B i σ)) ≤ 1/3 := by
  let X := fun i σ => Q i σ → A i σ
  let Y := fun i σ => R i σ → B i σ
  have bound (i : I) :
      fail (fun σ => P i σ ∧ Q i σ ∧ R i σ ∧ S i σ ∧ A i σ ∧ B i σ) ≤
        4/100 + (fail (X i) + fail (Y i)) := by
    have eq : (fun σ => P i σ ∧ Q i σ ∧ R i σ ∧ S i σ ∧ A i σ ∧ B i σ) =
        (fun σ => P i σ ∧ Q i σ ∧ R i σ ∧ S i σ ∧ X i σ ∧ Y i σ) := by
      funext σ; apply propext
      exact ⟨fun ⟨e,f,g,h,j,k⟩ => ⟨e,f,g,h,fun _ => j,fun _ => k⟩,
        fun ⟨e,f,g,h,j,k⟩ => ⟨e,f,g,h,j f,k g⟩⟩
    rw [eq]
    refine (fail_and (P i) _).trans ((add_le_add (p i) ((fail_and (Q i) _).trans
      (add_le_add (q i) ((fail_and (R i) _).trans (add_le_add (r i)
      ((fail_and (S i) _).trans (add_le_add (s i) (fail_and (X i) (Y i))))))))).trans ?_)
    linarith
  refine (Law.E_mono (D:=μ) bound).trans ?_
  rw [Law.E_add,Law.E_const,Law.E_add]
  have hx : μ.E (fun i => fail (X i)) ≤ 1/10 := fail_condition μ Q A a
  have hy : μ.E (fun i => fail (Y i)) ≤ 1/10 := fail_condition μ R B b
  linarith only [hx,hy]

lemma pair_of_sides (μ : Law I) (G : I → I → Equiv.Perm U → Prop)
    (one : ∀ j, μ.E (fun i => fail (G i j)) ≤ 1/3) :
    ∃ i j σ, G i j σ ∧ G j i σ.symm := by
  let M := Law.uniform (Equiv.Perm U)
  let E := fun t : (I × I) × Equiv.Perm U => ¬ (G t.1.1 t.1.2 t.2 ∧ G t.1.2 t.1.1 t.2.symm)
  have a : (μ.prod μ).E (fun t => fail (G t.1 t.2)) ≤ 1/3 := by
    rw [Law.E_prod,Law.E_comm μ μ (fun i j => fail (G i j))]
    exact (Law.E_mono (D:=μ) (g:=fun _ => 1/3) one).trans (μ.E_const _).le
  have b : (μ.prod μ).E (fun t => fail (G t.2 t.1)) ≤ 1/3 := by
    rw [Law.E_prod]
    exact (Law.E_mono (D:=μ) (g:=fun _ => 1/3) one).trans (μ.E_const _).le
  have e : ((μ.prod μ).prod M).P E < 1 := by
    rw [Law.P_prod]
    have elim (t : I × I) : M.P (fun σ => E (t,σ)) ≤ fail (G t.1 t.2) + fail (G t.2 t.1) := by
      rw [show M = Law.uniform _ from rfl,Law.P_uniform]
      have z := fail_and (G t.1 t.2) (fun σ => G t.2 t.1 σ.symm)
      rw [fail_symm] at z
      exact z
    apply lt_of_le_of_lt (Law.E_mono (D:=μ.prod μ) elim)
    rw [Law.E_add]
    linarith only [a,b]
  obtain ⟨⟨⟨i,j⟩,σ⟩,good⟩ := Law.P_find _ e
  exact ⟨i,j,σ,not_not.mp good⟩

theorem pairing : ∀ᶠ q : ℕ in atTop, ∀ {U V I : Type} [Fintype U] [Fintype V] [Fintype I]
    (μ : Law I) (p : I → Frame U V) (O : I → U → U → Prop)
    (H : I → Finset (Finset (Finset U))) (D : ℕ) (A B : I → I → Equiv.Perm U → Prop),
    Fintype.card U = N q → Fintype.card V = n q → 1 ≤ D → D ≤ q →
    (∀ i, (p i).Profile q) → (∀ i, Stars (H i) 16 q D) →
    (∀ i ⦃x y⦄, O i x y → O i y x) → (∀ i, Sparse (O i) q) →
    (∀ j σ, μ.P (fun i => Thin (p i).label (O j) q σ ∧ ¬A i j σ) ≤ 1/10) →
    (∀ j σ, μ.P (fun i => Meet (p i) (p j) q σ ∧ ¬B i j σ) ≤ 1/10) →
    ∃ i j σ, Good q p O H D A B i j σ ∧ Good q p O H D A B j i σ.symm := by
  filter_upwards [uniform,thin,meet,clean 16] with q hu ht hm hc
  intro U V I _ _ _ μ p O H D A B su sv d₁ d₂ prof stars sym sparse a b
  apply pair_of_sides μ
  intro j
  exact one_side μ (fun i => Uniform (p i).label (p j).label q)
    (fun i => Thin (p i).label (O j) q) (fun i => Meet (p i) (p j) q)
    (fun i => Clean (H i) (O j) q D) (fun i => A i j) (fun i => B i j)
    (fun i => hu _ _ su sv (prof i).fiber (prof j).fiber)
    (fun i => ht _ _ su sv (prof i).fiber (sparse j))
    (fun i => hm _ _ su sv (prof i) (prof j))
    (fun i => hc _ _ D su d₁ d₂ (stars i) (sym j) (sparse j)) (a j) (b j)

end
end PL567.Position
end

section
/- The trials and forbidden event supports for Liu §§5.1–5.2.
   Each prohibited support has a short witness after removing ANY edge.
   We condition away all such supports, which in particular includes both
   forbidden pairs and triangles. -/
namespace PL567.Frame
open Finset
open scoped Classical
noncomputable section
variable {U V : Type} [Fintype U] [DecidableEq U] (p : Frame U V)

def trials : Finset (Sym2 U) :=
  ((univ ×ˢ univ).filter fun a : U × U => p.Candidate a.1 a.2).image fun a => s(a.1,a.2)

def B (z : Finset (Sym2 U)) : SimpleGraph U where
  Adj x y := p.Candidate x y ∧ s(x,y) ∈ z
  symm := ⟨fun x y h => ⟨h.1.symm,Sym2.eq_swap (a:=x) (b:=y) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1.1.1 rfl⟩

def mixed (x y : U) : Finset U := univ.filter fun w => p.Link x w ∧ p.Candidate y w
def double (x y : U) : Finset U := univ.filter fun w => p.Candidate x w ∧ p.Candidate y w
def oneStep (x y : U) : Finset (Finset (Sym2 U)) :=
  (p.mixed x y).image fun w => {s(y,w)}
def twoStep (x y : U) : Finset (Finset (Sym2 U)) :=
  (p.double x y).image fun w => {s(x,w),s(y,w)}

def W (x y : U) : Finset (Finset (Sym2 U)) :=
  p.oneStep x y ∪ p.oneStep y x ∪ p.twoStep x y

def forbid : Finset (Finset (Sym2 U)) :=
  p.trials.powerset.filter fun b =>
    b.Nonempty ∧ ∀ x y, s(x,y) ∈ b → b.erase s(x,y) ∈ p.W x y

variable {p} {x y w : U} {b z : Finset (Sym2 U)}

@[simp] theorem mem_trials : s(x,y) ∈ p.trials ↔ p.Candidate x y := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hm,eq⟩ := mem_image.mp h
    have huv : p.Candidate u v := (mem_filter.mp hm).2
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact huv
    · exact huv.symm
  · intro h
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,h⟩,rfl⟩

theorem mem_oneStep :
    b ∈ p.oneStep x y ↔ ∃ w, (p.Link x w ∧ p.Candidate y w) ∧ {s(y,w)}=b := by
  simp [oneStep,mixed]

theorem mem_twoStep :
    b ∈ p.twoStep x y ↔ ∃ w, (p.Candidate x w ∧ p.Candidate y w) ∧ {s(x,w),s(y,w)}=b := by
  simp [twoStep,double]

theorem W_left (l : p.Link x w) (c : p.Candidate y w) : {s(y,w)} ∈ p.W x y :=
  mem_union.mpr (.inl (mem_union.mpr (.inl (mem_oneStep.mpr ⟨w,⟨l,c⟩,rfl⟩))))

theorem W_right (l : p.Link y w) (c : p.Candidate x w) : {s(x,w)} ∈ p.W x y :=
  mem_union.mpr (.inl (mem_union.mpr (.inr (mem_oneStep.mpr ⟨w,⟨l,c⟩,rfl⟩))))

theorem W_both (c : p.Candidate x w) (d : p.Candidate y w) : {s(x,w),s(y,w)} ∈ p.W x y :=
  mem_union.mpr (.inr (mem_twoStep.mpr ⟨w,⟨c,d⟩,rfl⟩))

theorem W_swap (hb : b ∈ p.W x y) : b ∈ p.W y x := by
  rcases mem_union.mp hb with h|h
  · exact mem_union.mpr (.inl (by rw [union_comm];exact h))
  · obtain ⟨w,⟨c,d⟩,rfl⟩ := mem_twoStep.mp h
    rw [pair_comm]
    exact W_both d c

theorem W_subset (hb : b ∈ p.W x y) : b ⊆ p.trials := by
  rcases mem_union.mp hb with h|h
  · rcases mem_union.mp h with h|h <;>
      obtain ⟨w,⟨_,d⟩,rfl⟩ := mem_oneStep.mp h <;>
      exact singleton_subset_iff.mpr (mem_trials.mpr d)
  · obtain ⟨w,⟨c,d⟩,rfl⟩ := mem_twoStep.mp h
    exact insert_subset (mem_trials.mpr c) (singleton_subset_iff.mpr (mem_trials.mpr d))

theorem W_nonempty (hb : b ∈ p.W x y) : b.Nonempty := by
  rcases mem_union.mp hb with h|h
  · rcases mem_union.mp h with h|h <;>
      obtain ⟨w,_,rfl⟩ := mem_oneStep.mp h <;> exact singleton_nonempty _
  · obtain ⟨w,_,rfl⟩ := mem_twoStep.mp h
    exact insert_nonempty _ _

theorem Path.witness (h : p.Path (p.B z) x y w) :
    ∃ b ∈ p.W x y, b ⊆ z ∧ b ⊆ {s(x,w),s(y,w)} := by
  rcases h with ⟨l,c,e⟩|⟨l,c,e⟩|⟨⟨c,e⟩,⟨d,f⟩⟩
  · exact ⟨_,W_left l c,singleton_subset_iff.mpr e,by simp⟩
  · exact ⟨_,W_right l c,singleton_subset_iff.mpr e,by simp⟩
  · exact ⟨_,W_both c d,insert_subset e (singleton_subset_iff.mpr f),Subset.refl _⟩

omit [Fintype U] [DecidableEq U] in
lemma Candidate.ne (h : p.Candidate x y) : x ≠ y := fun e => h.1.1 (congrArg p.label e)

omit [Fintype U] [DecidableEq U] in
lemma Link.ne (h : p.Link x y) : x ≠ y := fun e => h.f.ne (congrArg p.label e.symm)

theorem forbid_pair (l : p.Link x y) (a : p.Candidate x w) (b : p.Candidate y w) :
    {s(x,w),s(y,w)} ∈ p.forbid := by
  have hne : s(x,w) ≠ s(y,w) := by simp [a.ne,l.ne]
  refine mem_filter.mpr ⟨mem_powerset.mpr (W_subset (W_both a b)),insert_nonempty _ _,?_⟩
  intro u v h
  rcases mem_insert.mp h with e|e
  · have hh : ({s(x,w),s(y,w)} : Finset (Sym2 U)).erase s(x,w) ∈ p.W x w := by
      simpa [hne,Sym2.eq_swap (a:=w) (b:=y)] using W_left l b.symm
    rw [e]
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hh
    · exact W_swap hh
  · have hh : ({s(x,w),s(y,w)} : Finset (Sym2 U)).erase s(y,w) ∈ p.W y w := by
      simpa [erase_insert_of_ne hne,Sym2.eq_swap (a:=w) (b:=x)] using W_left l.symm a.symm
    replace e := mem_singleton.mp e
    rw [e]
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hh
    · exact W_swap hh

theorem forbid_tri (a : p.Candidate x y) (b : p.Candidate x w) (c : p.Candidate y w) :
    {s(x,y),s(x,w),s(y,w)} ∈ p.forbid := by
  have h₁ : s(x,y) ≠ s(x,w) := by simp [c.ne,b.ne]
  have h₂ : s(x,y) ≠ s(y,w) := by simp [a.ne,b.ne]
  have h₃ : s(x,w) ≠ s(y,w) := by simp [a.ne,b.ne]
  let T : Finset (Sym2 U) := {s(x,y),s(x,w),s(y,w)}
  refine mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset (mem_trials.mpr a) (W_subset (W_both b c))),insert_nonempty _ _,?_⟩
  intro u v h
  rcases mem_insert.mp h with e|e
  · have hh : T.erase s(x,y) ∈ p.W x y := by simpa [T,h₁,h₂] using W_both b c
    rw [e]
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hh
    · exact W_swap hh
  rcases mem_insert.mp e with e|e
  · have hh : T.erase s(x,w) ∈ p.W x w := by
      simpa [T,erase_insert_of_ne h₁,h₃,Sym2.eq_swap (a:=w) (b:=y)] using W_both a c.symm
    rw [e]
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hh
    · exact W_swap hh
  · have hh : T.erase s(y,w) ∈ p.W y w := by
      simpa [T,erase_insert_of_ne h₂,erase_insert_of_ne h₃,Sym2.eq_swap (a:=y) (b:=x),Sym2.eq_swap (a:=w) (b:=x)] using W_both a.symm b.symm
    replace e := mem_singleton.mp e
    rw [e]
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hh
    · exact W_swap hh

theorem supplement (h : avoid p.forbid z) : Supplement p.J (p.B z) := by
  constructor
  · intro x y e
    exact ⟨e.1.2.2.1,e.1.2.2.2.1⟩
  · rintro x y l ⟨w,a,b⟩
    exact h _ (forbid_pair l a.1 b.1) (insert_subset a.2 (singleton_subset_iff.mpr b.2))
  · rintro x y a ⟨w,b,c⟩
    exact h _ (forbid_tri a.1 b.1 c.1)
      (insert_subset a.2 (insert_subset b.2 (singleton_subset_iff.mpr c.2)))

end
end PL567.Frame
end

section
/- Elementary fibre counting for Liu §§5.1–5.2. -/
namespace PL567.Frame
open Finset
open scoped Classical
noncomputable section
variable {U V : Type} [Fintype U] [Fintype V] {p : Frame U V} {q : ℕ} {x y : U}

omit [Fintype U] [Fintype V] in
lemma card_cover {I J : Type} (A : Finset I) (D : Finset J) (B : J → Finset I)
    (hc : ∀ i ∈ A, ∃ j ∈ D, i ∈ B j)
    {a b : ℝ} (hd : (D.card:ℝ) ≤ a) (hb : ∀ j ∈ D, ((B j).card:ℝ) ≤ b) (h0 : 0 ≤ b) :
    (A.card:ℝ) ≤ a * b := by
  have hsub : A ⊆ D.biUnion B := by
    intro i hi; exact mem_biUnion.mpr (hc i hi)
  calc
    _ ≤ ((∑ j ∈ D, (B j).card : ℕ):ℝ) := Nat.cast_le.mpr
      ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _j ∈ D, b := by rw [Nat.cast_sum];exact sum_le_sum hb
    _ = (D.card:ℝ) * b := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hd h0

omit [Fintype U] [Fintype V] in
lemma cover_union {I : Type} (A B C : Finset I) (hc : ∀ i ∈ A, i ∈ B ∨ i ∈ C)
    {a b : ℝ} (hb : (B.card:ℝ) ≤ a) (hc' : (C.card:ℝ) ≤ b) :
    (A.card:ℝ) ≤ a + b := by
  have hsub : A ⊆ B ∪ C := fun i hi => mem_union.mpr (hc i hi)
  have he := (card_le_card hsub).trans (card_union_le B C)
  exact le_trans (by exact_mod_cast he : (A.card:ℝ) ≤ (B.card:ℝ)+C.card) (add_le_add hb hc')

lemma Profile.fan (h : p.Profile q) (z : V) :
    ((univ.filter (p.F z)).card : ℝ) ≤ Scale.D0 q * Scale.M q := by
  refine card_cover _ (univ.filter (p.P.Adj z))
    (fun w => univ.filter fun x => p.label x=w) ?_ (h.degree z) ?_ (by positivity)
  · intro x hx
    exact ⟨p.label x,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  · intro w _
    rw [h.fiber]

lemma Profile.two (h : p.Profile q) (x : U) :
    ((univ.filter fun y => ∃ z, p.P.Adj (p.label x) z ∧ p.F z y).card : ℝ)
      ≤ Scale.D0 q ^ 2 * Scale.M q := by
  rw [sq,mul_assoc]
  refine card_cover _ (univ.filter (p.P.Adj (p.label x)))
    (fun z => univ.filter (p.F z)) ?_ (h.degree _) (fun z _ => h.fan z)
      (by unfold Scale.D0 Scale.d;positivity)
  intro y hy
  obtain ⟨z,e,f⟩ := (mem_filter.mp hy).2
  exact ⟨z,mem_filter.mpr ⟨mem_univ _,e⟩,mem_filter.mpr ⟨mem_univ _,f⟩⟩

lemma Profile.candidate_card (h : p.Profile q) (x : U) :
    ((univ.filter (p.Candidate x)).card : ℝ) ≤ Scale.D0 q ^ 2 * Scale.M q := by
  apply le_trans _ (h.two x)
  apply Nat.cast_le.mpr
  refine card_le_card ?_
  intro y hy
  obtain ⟨z,a,b⟩ := (mem_filter.mp hy).2.2.1
  exact mem_filter.mpr ⟨mem_univ _,z,(p.sub a).symm,p.sub b⟩

lemma Profile.double_card (h : p.Profile q) (x y : U) :
    ((p.double x y).card : ℝ) ≤ Scale.D0 q ^ 2 * Scale.M q := by
  apply le_trans _ (h.candidate_card x)
  exact Nat.cast_le.mpr (card_le_card (fun _ hw =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.1⟩))

lemma Profile.link_card (h : p.Profile q) (x : U) :
    ((univ.filter (p.Link x)).card : ℝ) ≤ Scale.D0 q * (2*(Scale.b q:ℝ)^2) := by
  refine card_cover _ (univ.filter (p.P.Adj (p.label x)))
    (fun z => univ.filter fun w => p.label w=z ∧ p.Link x w) ?_ (h.degree _) ?_ (by positivity)
  · intro w hw
    have e : p.Link x w := (mem_filter.mp hw).2
    exact ⟨p.label w,mem_filter.mpr ⟨mem_univ _,e.symm.f⟩,mem_filter.mpr ⟨mem_univ _,rfl,e⟩⟩
  · intro z _
    exact_mod_cast h.per x z

lemma Profile.mixed_card (h : p.Profile q) (a : p.Apart x y) :
    ((p.mixed x y).card : ℝ) ≤ (Scale.d q/(q:ℝ)^17) * (2*(Scale.b q:ℝ)^2) := by
  refine card_cover _ (univ.filter fun z => p.P.Adj (p.label x) z ∧ EE p.P z (p.label y))
    (fun z => univ.filter fun w => p.label w=z ∧ p.Link x w) ?_ (h.transfer a.1 a.2) ?_
      (by positivity)
  · intro w hw
    obtain ⟨l,c⟩ := (mem_filter.mp hw).2
    obtain ⟨z,yz,wz⟩ := c.2.1
    exact ⟨p.label w,mem_filter.mpr ⟨mem_univ _,l.symm.f,z,(p.sub wz).symm,(p.sub yz).symm⟩,
      mem_filter.mpr ⟨mem_univ _,rfl,l⟩⟩
  · intro z _
    exact_mod_cast h.per x z

end
end PL567.Frame
end

section
/- Explicit checks of Liu equations (17)–(20). -/
namespace PL567.Scale
noncomputable section
variable {q : ℕ}

def suppCap (q : ℕ) : ℝ := (t q:ℝ)/(q:ℝ)^15
def fund (q : ℕ) : ℝ := D0 q ^ 2 * M q
def fringe (q : ℕ) : ℝ := (d q/(q:ℝ)^17) * (2*(b q:ℝ)^2)
def linkCap (q : ℕ) : ℝ := D0 q * (2*(b q:ℝ)^2)

lemma monotone_pow (hq : 64 ≤ q) {u v : ℝ} (he : u ≤ v) :
    (q:ℝ)^u ≤ (q:ℝ)^v :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤q by omega)) he

lemma factor (hq : 64 ≤ q) {u v : ℝ} (he : u + 1/2 ≤ v) :
    8 * (q:ℝ)^u ≤ (q:ℝ)^v := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hs : (8:ℝ) ≤ (q:ℝ)^((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) hp.le).mpr (by norm_num; exact_mod_cast hq)
  apply le_trans _ (monotone_pow hq he)
  rw [Real.rpow_add hp,mul_comm]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

lemma supp_upper (hq : 64 ≤ q) :
    supp q ≤ (q:ℝ)^((-32999:ℝ)/100) := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hx : 0 < x q := by unfold x;positivity
  unfold supp
  apply le_trans (div_le_div_of_nonneg_left (by positivity) hx (x_le q))
  unfold x
  rw [← Real.rpow_natCast (q:ℝ) 6,← Real.rpow_sub hp]
  exact monotone_pow hq (by norm_num [eta])

lemma supp_valid (hq : 64 ≤ q) {I : Type} : PL567.Valid (fun _ : I => supp q) := by
  intro _
  refine ⟨by unfold supp;positivity, (supp_upper hq).trans ?_⟩
  simpa using (monotone_pow hq (by norm_num : (-32999:ℝ)/100 ≤ 0))

lemma fund_eq (hq : 64 ≤ q) : fund q=(q:ℝ)^((6502:ℝ)/10) := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  rw [fund,D0_eq (by omega),M_eq,Nat.cast_pow,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add_natCast hp.ne']
  congr 1;norm_num

lemma fringe_eq (hq : 64 ≤ q) : fringe q=2*(q:ℝ)^((3191:ℝ)/10) := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  rw [fringe,d,b,Nat.cast_pow,← pow_mul,mul_left_comm,← Real.rpow_sub_natCast hp.ne',
    ← Real.rpow_add_natCast hp.ne']
  congr 2;norm_num

lemma linkCap_eq (hq : 64 ≤ q) : linkCap q=2*(q:ℝ)^((3371:ℝ)/10) := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  rw [linkCap,D0_eq (by omega),b,Nat.cast_pow,← pow_mul,mul_left_comm,
    ← Real.rpow_add_natCast hp.ne']
  congr 2;norm_num

lemma path_estimate (hq : 64 ≤ q) :
    fringe q*supp q + fringe q*supp q + fund q*supp q^2 ≤ 1/(q:ℝ)^9 := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hs := supp_upper hq
  have hf : fringe q*supp q ≤ 2*(q:ℝ)^((-19:ℝ)/2) := by
    rw [fringe_eq hq]
    refine le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
    rw [mul_assoc,← Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_left (monotone_pow hq (by norm_num)) (by norm_num)
  have hu : fund q*supp q^2 ≤ (q:ℝ)^((-19:ℝ)/2) := by
    rw [fund_eq hq]
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold supp; positivity) hs 2) (by positivity)) ?_
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    exact monotone_pow hq (by norm_num)
  have he := factor hq (by norm_num : (-19:ℝ)/2 + 1/2 ≤ -9)
  rw [Real.rpow_neg hp.le,show (9:ℝ)=↑(9:ℕ) by norm_num,Real.rpow_natCast,← one_div] at he
  linarith only [hf,hu,he,show 0 ≤ (q:ℝ)^((-19:ℝ)/2) by positivity]

lemma cap_estimate (hq : 64 ≤ q) : 4 * (fund q * supp q) ≤ suppCap q := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  unfold suppCap
  apply le_trans _ (div_le_div_of_nonneg_right (x_le q) (by positivity))
  rw [fund_eq hq,x,← Real.rpow_sub_natCast hp.ne']
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (supp_upper hq) (by positivity)) (by norm_num : (0:ℝ) ≤ 4))
  rw [← Real.rpow_add hp]
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 8) (by positivity))
    (factor hq (by norm_num [eta]))

lemma cap_upper (hq : 64 ≤ q) : suppCap q ≤ 2*(q:ℝ)^((321:ℝ)) := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  unfold suppCap
  apply le_trans (div_le_div_of_nonneg_right (t_le_two (show 1≤q by omega)) (by positivity))
  rw [x,mul_div_assoc,← Real.rpow_sub_natCast hp.ne']
  exact mul_le_mul_of_nonneg_left (monotone_pow hq (by norm_num [eta])) (by norm_num)
end
end PL567.Scale
end

section
/- Equations (18), (19), Liu §5.1 and the one-pair witness budget of §5.2. -/
namespace PL567.Frame
open Finset
open scoped Classical
noncomputable section
variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] {p : Frame U V} {q : ℕ} {x y : U}

private lemma union_bound {I : Type} [DecidableEq I] (f : I → ℝ) (hf : ∀ i, 0 ≤ f i)
    (A B : Finset I) {a b : ℝ} (ha : ∑ i ∈ A, f i ≤ a) (hb : ∑ i ∈ B, f i ≤ b) :
    ∑ i ∈ A ∪ B, f i ≤ a + b := by
  have h : 0 ≤ ∑ i ∈ A ∩ B, f i := sum_nonneg (fun i _ => hf i)
  linarith only [h,ha,hb,show ∑ i ∈ A ∪ B, f i + ∑ i ∈ A ∩ B, f i = ∑ i ∈ A, f i + ∑ i ∈ B, f i from sum_union_inter]

lemma Profile.one_cost (h : p.Profile q) (a : p.Apart x y) :
    ∑ b ∈ p.oneStep x y, cost p.trials (fun _ => Scale.supp q) b ≤ Scale.fringe q*Scale.supp q := by
  have hc : ((p.oneStep x y).card:ℝ) ≤ Scale.fringe q :=
    le_trans (Nat.cast_le.mpr card_image_le) (h.mixed_card a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by unfold Scale.supp; positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨w,⟨_,c⟩,rfl⟩ := mem_oneStep.mp hb
  rw [cost_prod (singleton_subset_iff.mpr (mem_trials.mpr c))]
  simp

lemma Profile.two_cost (h : p.Profile q) (a : p.Apart x y) :
    ∑ b ∈ p.twoStep x y, cost p.trials (fun _ => Scale.supp q) b ≤ Scale.fund q*Scale.supp q^2 := by
  have hc : ((p.twoStep x y).card:ℝ) ≤ Scale.fund q :=
    le_trans (Nat.cast_le.mpr card_image_le) (h.double_card x y)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨w,⟨c,d⟩,rfl⟩ := mem_twoStep.mp hb
  have hxy : x ≠ y := fun e => a.1 (congrArg p.label e)
  have hne : s(x,w) ≠ s(y,w) := by simp [hxy,c.ne]
  rw [cost_prod (W_subset (W_both c d)),prod_const,card_pair hne]

lemma Profile.w_cost (h : p.Profile q) (hq : 64 ≤ q) (a : p.Apart x y) :
    ∑ b ∈ p.W x y, cost p.trials (fun _ => Scale.supp q) b ≤ 1/(q:ℝ)^9 := by
  let f := cost p.trials (fun _ => Scale.supp q)
  have hf : ∀ b, 0 ≤ f b := cost_nn (Scale.supp_valid hq) _
  exact le_trans (union_bound f hf _ _
    (union_bound f hf _ _ (h.one_cost a) (h.one_cost a.symm)) (h.two_cost a))
    (Scale.path_estimate hq)

lemma Profile.supp_budget (h : p.Profile q) (hq : 64 ≤ q) :
    Budget p.trials (fun _ => Scale.supp q) p.forbid (1/(q:ℝ)^9) := by
  let c := cost p.trials (fun _ => Scale.supp q)
  have hc : ∀ b, 0 ≤ c b := cost_nn (Scale.supp_valid hq) _
  have hp : 0 ≤ Scale.supp q := by unfold Scale.supp;positivity
  refine ⟨fun b hb => (mem_filter.mp hb).2.1,?_⟩
  intro i
  by_cases hi : i ∈ p.trials
  · obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hi
    have hxy : p.Candidate x y := (mem_filter.mp hx).2
    let A := p.forbid.filter fun b => s(x,y) ∈ b
    let f := fun b : Finset (Sym2 U) => b.erase s(x,y)
    have hf : ∀ b ∈ A, insert s(x,y) (f b) = b :=
      fun b hb => insert_erase (mem_filter.mp hb).2
    have hj : Set.InjOn f A := by
      intro b hb d hd e
      exact (hf b hb).symm.trans ((congrArg (insert s(x,y)) e).trans (hf d hd))
    have hu : A.image f ⊆ p.W x y := by
      intro b hb
      obtain ⟨b,hb₀,rfl⟩ := mem_image.mp hb
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hb₀
      exact (mem_filter.mp h₁).2.2 _ _ h₂
    change ∑ b ∈ A, c b ≤ _
    calc
      _ = (∑ b ∈ A.image f, c b) * Scale.supp q := by
        rw [sum_image hj,sum_mul]
        refine sum_congr rfl fun b hb => ?_
        have hs := mem_powerset.mp (mem_filter.mp (mem_filter.mp hb).1).1
        have hh : f b ⊆ p.trials := (erase_subset _ _).trans hs
        unfold c
        rw [cost_prod hs,cost_prod hh,mul_comm]
        nth_rw 1 [← hf b hb]
        rw [prod_insert (show s(x,y) ∉ f b from notMem_erase _ _)]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg hu (fun b _ _ => hc b)).trans (h.w_cost hq hxy.1)) hp
  · have he : (p.forbid.filter fun b => i ∈ b) = ∅ := by
      refine eq_empty_of_forall_notMem fun b hb => ?_
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
      exact hi (mem_powerset.mp (mem_filter.mp h₁).1 h₂)
    rw [he,sum_empty]
    positivity

lemma Profile.supp_degree (h : p.Profile q) (hq : 64 ≤ q) (x : U) :
    cond p.trials (fun _ => Scale.supp q) p.forbid
      (fun z => Scale.suppCap q ≤ ((univ.filter ((p.B z).Adj x)).card : ℝ))
      ≤ Real.exp (-(Scale.suppCap q)/2) := by
  let A := univ.filter (p.Candidate x)
  let I := A.image fun y => s(x,y)
  have hs : I ⊆ p.trials := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact mem_trials.mpr (mem_filter.mp hy).2
  have hI : (I.card:ℝ) ≤ Scale.fund q :=
    le_trans (Nat.cast_le.mpr card_image_le) (h.candidate_card x)
  have ht : 4 * ∑ _i ∈ I, Scale.supp q ≤ Scale.suppCap q := by
    rw [sum_const,nsmul_eq_mul]
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hI (by unfold Scale.supp;positivity)) (by norm_num))
      (Scale.cap_estimate hq)
  have hp : Valid (fun _ : Sym2 U => Scale.supp q) := Scale.supp_valid hq
  refine le_trans ?_ (cond_upper hp p.forbid hs ht)
  unfold cond
  apply div_le_div_of_nonneg_right _ (pr_nn hp _ _)
  refine pr_mono hp ?_
  intro z _ hz
  have he : (univ.filter ((p.B z).Adj x)).card ≤ (z ∩ I).card := by
    refine card_le_card_of_injOn (fun y => s(x,y)) ?_ ?_
    · intro y hy
      have hxy := (mem_filter.mp hy).2
      exact mem_inter.mpr ⟨hxy.2,mem_image.mpr ⟨y,
        mem_filter.mpr ⟨mem_univ _,hxy.1⟩,rfl⟩⟩
    · intro y _ w _ h
      rcases Sym2.eq_iff.mp h with a|a
      · exact a.2
      · exact a.2.trans a.1
  exact ⟨hz.1.trans (Nat.cast_le.mpr he),hz.2⟩

end
end PL567.Frame
end

section
/- The maximum degree of the blocking relation, Liu §5.2 (20). -/

namespace PL567
open Finset
open scoped Classical
noncomputable section

namespace Scale
lemma blocked_estimate {q : ℕ} (hq : 256 ≤ q) :
    (((M q:ℝ) + D0 q * M q) + fund q) +
      (linkCap q * suppCap q + (suppCap q * linkCap q + suppCap q * suppCap q)) ≤
      (N q:ℝ) / (q:ℝ)^13 := by
  have hq' : 64 ≤ q := by omega
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  let r := (q:ℝ)^((6581:ℝ)/10)
  have hr : 0 ≤ r := by unfold r;positivity
  have hm : (M q:ℝ) ≤ r := by
    rw [M_eq,Nat.cast_pow,← Real.rpow_natCast]
    exact monotone_pow hq' (by norm_num)
  have hd : D0 q * M q ≤ r := by
    rw [D0_eq (by omega),M_eq,Nat.cast_pow,← Real.rpow_add_natCast hp.ne']
    exact monotone_pow hq' (by norm_num)
  have hf : fund q ≤ r := by
    rw [fund_eq hq']
    exact monotone_pow hq' (by norm_num)
  have hl : linkCap q * suppCap q ≤ 4 * r := by
    rw [linkCap_eq hq']
    refine le_trans (mul_le_mul_of_nonneg_left (cap_upper hq') (by positivity)) ?_
    calc
      _ = 4*((q:ℝ)^((3371:ℝ)/10) * (q:ℝ)^(321:ℝ)) := by ring
      _ ≤ 4*r := by
        rw [← Real.rpow_add hp]
        exact mul_le_mul_of_nonneg_left (monotone_pow hq' (by norm_num)) (by norm_num)
  have hs : suppCap q * suppCap q ≤ 4*r := by
    have hn : 0 ≤ suppCap q := by unfold suppCap;positivity
    refine le_trans (mul_self_le_mul_self hn (cap_upper hq')) ?_
    calc
      _ = 4*((q:ℝ)^(321:ℝ) * (q:ℝ)^(321:ℝ)) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add hp]
        exact mul_le_mul_of_nonneg_left (monotone_pow hq' (by norm_num)) (by norm_num)
  have h16 : 16*r ≤ (N q:ℝ)/(q:ℝ)^13 := by
    have hu : (16:ℝ) ≤ (q:ℝ)^((1:ℝ)/2) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by norm_num) hp.le).mpr (by norm_num; exact_mod_cast hq)
    apply le_trans (mul_le_mul_of_nonneg_right hu hr)
    unfold r
    rw [N_eq,Nat.cast_pow,← Real.rpow_add hp,← Real.rpow_natCast (q:ℝ) 672,← Real.rpow_sub_natCast hp.ne']
    exact monotone_pow hq' (by norm_num)
  linarith only [hm,hd,hf,hl,hs,hr,h16]
end Scale

namespace Frame
variable {U V : Type} [Fintype U] [Fintype V] {p : Frame U V} {q : ℕ}

lemma Profile.near_card (h : p.Profile q) (x : U) :
    ((univ.filter (fun y => ¬p.Apart x y)).card:ℝ)
       ≤ (Scale.M q:ℝ) + Scale.D0 q * Scale.M q := by
  refine cover_union _ (univ.filter fun y => p.label y = p.label x) (univ.filter (p.F (p.label x)))
    ?_ (by rw [h.fiber]) (h.fan _)
  intro y hy
  by_cases he : p.label x = p.label y
  · exact .inl (mem_filter.mpr ⟨mem_univ _,he.symm⟩)
  · exact .inr (mem_filter.mpr ⟨mem_univ _,by
      by_contra hh; exact (mem_filter.mp hy).2 ⟨he,hh⟩⟩)

omit [Fintype V] in
lemma paths_count (r s : U → U → Prop) {a b : ℝ}
    (hr : ∀ x, ((univ.filter (r x)).card:ℝ) ≤ a)
    (hs : ∀ x, ((univ.filter (s x)).card:ℝ) ≤ b)
    (sym : ∀ ⦃x y⦄, s x y → s y x) (x : U) :
    ((univ.filter fun y => ∃ w, r x w ∧ s y w).card : ℝ) ≤ a*b := by
  refine card_cover _ (univ.filter (r x)) (fun w => univ.filter (s w)) ?_ (hr _)
    (fun w _ => hs w) ((Nat.cast_nonneg _).trans (hs x))
  intro y hy
  obtain ⟨w,hw,hw'⟩ := (mem_filter.mp hy).2
  exact ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩,mem_filter.mpr ⟨mem_univ _,sym hw'⟩⟩

lemma Profile.paths_card (h : p.Profile q) {G : SimpleGraph U}
    (hg : ∀ x, ((univ.filter (G.Adj x)).card:ℝ) ≤ Scale.suppCap q) (x : U) :
    ((univ.filter fun y => ∃ w, p.Path G x y w).card:ℝ) ≤
      Scale.linkCap q * Scale.suppCap q +
        (Scale.suppCap q * Scale.linkCap q + Scale.suppCap q * Scale.suppCap q) := by
  let A := univ.filter fun y => ∃ w, p.Link x w ∧ G.Adj y w
  let D := univ.filter fun y => ∃ w, G.Adj x w ∧ p.Link y w
  let E := univ.filter fun y => ∃ w, G.Adj x w ∧ G.Adj y w
  have hd := paths_count G.Adj p.Link hg h.link_card (fun _ _ => Link.symm) x
  have he := paths_count G.Adj G.Adj hg hg (fun _ _ h => h.symm) x
  have ha := paths_count p.Link G.Adj h.link_card hg (fun _ _ h => h.symm) x
  refine cover_union _ A (D ∪ E) ?_ ha (cover_union _ D E (fun _ hh => mem_union.mp hh) hd he)
  intro y hy
  obtain ⟨w,hw⟩ := (mem_filter.mp hy).2
  rcases hw with a|b|c
  · exact .inl (mem_filter.mpr ⟨mem_univ _,w,a⟩)
  · exact .inr (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,w,b.symm⟩)))
  · exact .inr (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,w,c⟩)))

lemma Profile.blocked_degree (h : p.Profile q) (hq : 256 ≤ q) {G : SimpleGraph U}
    (hg : ∀ x, ((univ.filter (G.Adj x)).card:ℝ) ≤ Scale.suppCap q) (x : U) :
    ((univ.filter (p.Blocked G x)).card:ℝ) ≤ (Scale.N q:ℝ)/(q:ℝ)^13 := by
  let A := univ.filter fun y => ¬p.Apart x y
  let B := univ.filter fun y => ∃ z, p.P.Adj (p.label x) z ∧ p.F z y
  let C := univ.filter fun y => ∃ w, p.Path G x y w
  refine le_trans (cover_union _ (A ∪ B) C ?_
    (cover_union _ A B (fun _ hb => mem_union.mp hb) (h.near_card x) (h.two x))
    (h.paths_card hg x)) (Scale.blocked_estimate hq)
  intro y hy
  rcases (mem_filter.mp hy).2 with a | ⟨z,⟨a,b⟩|⟨a,b⟩⟩ | c
  · exact .inl (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,a⟩)))
  · exact .inl (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,z,(p.sub a).symm,b⟩)))
  · exact .inl (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,z,(show p.P.Adj _ _ from b).symm,p.sub a⟩)))
  · exact .inr (mem_filter.mpr ⟨mem_univ _,c⟩)
end Frame
end
end PL567
end

section
/- The two forbidden-crowd bounds imply a simultaneous mixing estimate for
all sets and every collection of light intermediate labels. -/

open Finset SimpleGraph
open scoped Classical
namespace PL567
noncomputable section

def K₀ : ℕ := 1000000
def K₁ : ℕ := 2 * K₀
def K₂ : ℕ := 1000000000
def R₀ : ℕ := 800000000

theorem rare {U V : Type} {R : V → V → V → Prop} (π : U → V) {X Y : Finset U}
    (hx : X.Nonempty) (hy : Y.Nonempty)
    (row : ∀ w, (R₀ / 2) * (X.filter fun x => ∃ y, R (π x) y w).card ≤ X.card)
    (col : ∀ w, (R₀ / 2) * (Y.filter fun y => ∃ x, R x (π y) w).card ≤ Y.card)
    (h : ¬ Crowd R K₁ K₂) :
    100 * pairs X Y (fun x y => ∃ w, R (π x) (π y) w) ≤ X.card * Y.card := by
  have eq : 4*100*K₀ = R₀/2 := by decide
  rw [← eq] at row col
  by_contra! hu
  exact h (crowd π hx hy row col hu.le (by decide) (by decide) (by decide))

namespace Frame
variable {U V : Type} {p : Frame U V} {B : SimpleGraph U} {X Y : Finset U} {Z : V → Prop}

def Small (p : Frame U V) (Z : V → Prop) (X : Finset U) :=
  ∀ z, Z z → R₀ * (X.filter (p.F z)).card ≤ X.card

def Fan (p : Frame U V) (B : SimpleGraph U) (x y w : U) :=
  p.Apart x y ∧ p.Path B x y w

def Fork (P : SimpleGraph V) (x y w : V) :=
  x ≠ y ∧ ¬ P.Adj x y ∧ P.Adj w x ∧ P.Adj w y

def Except (p : Frame U V) (B : SimpleGraph U) (Z : V → Prop) (x y : U) :=
  p.Close x y ∨ (∃ w, Z w ∧ Fork p.P (p.label x) (p.label y) w) ∨
    ∃ w, Z (p.label w) ∧ p.Fan B x y w

def Mixed (p : Frame U V) (B : SimpleGraph U) (h : ℕ) :=
  ∀ (X Y : Finset U) Z, h ≤ X.card → h ≤ Y.card → p.Small Z X → p.Small Z Y →
    20 * pairs X Y (p.Except B Z) ≤ X.card * Y.card

theorem fork_few (hx : X.Nonempty) (hy : Y.Nonempty)
    (sx : p.Small Z X) (sy : p.Small Z Y) (h : ¬ Crowd (Fork p.P) K₁ K₂) :
    100 * pairs X Y (fun x y => ∃ w, Z w ∧ Fork p.P (p.label x) (p.label y) w)
      ≤ X.card * Y.card := by
  let R := fun x y w => Z w ∧ Fork p.P x y w
  have no : ¬ Crowd R K₁ K₂ := by
    rintro ⟨f,g,ig,ne,e⟩
    refine h ⟨f,g,ig,ne,?_⟩
    intro j
    obtain ⟨i,l,_,t⟩ := e j
    exact ⟨i,l,t⟩
  apply rare (R:=R) p.label hx hy _ _ no
  · intro w
    by_cases hw : Z w
    · refine le_trans (Nat.mul_le_mul (Nat.div_le_self ..) (card_le_card ?_)) (sx w hw)
      intro x m
      obtain ⟨i,_,_,_,_,f,_⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨i,f⟩
    · simp [R,hw]
  · intro w
    by_cases hw : Z w
    · refine le_trans (Nat.mul_le_mul (Nat.div_le_self ..) (card_le_card ?_)) (sy w hw)
      intro y m
      obtain ⟨i,_,_,_,_,_,f⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨i,f⟩
    · simp [R,hw]

theorem fan_row (sx : p.Small Z X) (bh : ∀ w, R₀ * (X.filter (B.Adj w)).card ≤ X.card)
    (w : U) :
    R₀/2 * (X.filter fun x => ∃ y, Z (p.label w) ∧ p.Fan B x y w).card ≤ X.card := by
  by_cases hw : Z (p.label w)
  · have sub : (X.filter fun x => ∃ y, Z (p.label w) ∧ p.Fan B x y w) ⊆
        X.filter (p.F (p.label w)) ∪ X.filter (B.Adj w) := by
      intro x e
      obtain ⟨i,y,_,_,path⟩ := mem_filter.mp e
      rcases path with ⟨l,_⟩|⟨_,l⟩|⟨l,_⟩
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨i,l.f⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨i,l.symm⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨i,l.symm⟩))
    apply le_trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..)))
    have a := sx _ hw
    have b := bh w
    unfold R₀ at *
    omega
  · simp [hw]

theorem fan_few (hx : X.Nonempty) (hy : Y.Nonempty)
    (sx : p.Small Z X) (sy : p.Small Z Y)
    (bx : ∀ w, R₀ * (X.filter (B.Adj w)).card ≤ X.card)
    (by' : ∀ w, R₀ * (Y.filter (B.Adj w)).card ≤ Y.card)
    (h : ¬ Crowd (p.Fan B) K₁ K₂) :
    100 * pairs X Y (fun x y => ∃ w, Z (p.label w) ∧ p.Fan B x y w)
      ≤ X.card * Y.card := by
  let R := fun x y w => Z (p.label w) ∧ p.Fan B x y w
  have no : ¬ Crowd R K₁ K₂ := by
    rintro ⟨f,g,ig,ne,e⟩
    refine h ⟨f,g,ig,ne,?_⟩
    intro j
    obtain ⟨i,l,_,t⟩ := e j
    exact ⟨i,l,t⟩
  apply rare (R:=R) id hx hy (fan_row sx bx) _ no
  intro w
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (fan_row sy by' w)
  intro y m
  obtain ⟨i,x,z,a,e⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨i,x,z,a.symm,e.symm⟩

theorem mix [Fintype U] [Fintype V] {h q : ℕ} (hp : p.Profile q) (hpos : 0 < h)
    (hh : 2*100^2*((q^2+2)*Scale.M q) ≤ h)
    (hb : ∀ w, R₀ * (univ.filter (B.Adj w)).card ≤ h)
    (hf : ¬ Crowd (Fork p.P) K₁ K₂) (hg : ¬ Crowd (p.Fan B) K₁ K₂) :
    p.Mixed B h := by
  intro X Y Z hx hy sx sy
  have xp := card_pos.mp (hpos.trans_le hx)
  have yp := card_pos.mp (hpos.trans_le hy)
  have b : ∀ W : Finset U, h ≤ W.card → ∀ w, R₀ * (W.filter (B.Adj w)).card ≤ W.card :=
    fun W hw w => le_trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _
      (subset_univ _)))) ((hb w).trans hw)
  have a := hp.close X Y (hh.trans hx) (hh.trans hy)
  have c := fork_few xp yp sx sy hf
  have d := fan_few xp yp sx sy (b X hx) (b Y hy) hg
  let J := fun x y => ∃ w, Z w ∧ Fork p.P (p.label x) (p.label y) w
  let L := fun x y => ∃ w, Z (p.label w) ∧ p.Fan B x y w
  have s : pairs X Y (p.Except B Z) ≤ pairs X Y p.Close + (pairs X Y J + pairs X Y L) :=
    (pairs.union X Y p.Close (fun x y => J x y ∨ L x y)).trans
      (Nat.add_le_add_left (pairs.union X Y J L) _)
  change 100 * pairs X Y J ≤ _ at c
  change 100 * pairs X Y L ≤ _ at d
  omega

theorem fork_tie {S : Type} [Fintype S] [Fintype V] (t : Finset (S ↪ V)) {x y z : V}
    (h : Fork (RandomBlock.shadowOf t) x y z) : RandomBlock.Tie t x y z := by
  obtain ⟨ne,na,hx,hy⟩ := h
  obtain ⟨i,_,a,b,e,rfl,rfl⟩ := hx
  obtain ⟨j,_,c,d,_,eq,rfl⟩ := hy
  refine ⟨i.val,i.prop,j.val,j.prop,?_,(RandomBlock.mem_labels _).mpr ⟨_,rfl⟩,
    (RandomBlock.mem_labels _).mpr ⟨_,rfl⟩,(RandomBlock.mem_labels _).mpr ⟨_,rfl⟩,
    (RandomBlock.mem_labels _).mpr ⟨_,eq⟩⟩
  intro u
  have v : i = j := Subtype.ext u
  subst j
  exact na ⟨i,trivial,b,d,fun h => ne (congrArg i.val h),rfl,rfl⟩

theorem no_fork {S : Type} [Fintype S] [Fintype V] {t : Finset (S ↪ V)}
    (h : ¬ Crowd (RandomBlock.Tie t) K₁ K₂) :
    ¬ Crowd (Fork (RandomBlock.shadowOf t)) K₁ K₂ := by
  rintro ⟨f,g,ig,ne,e⟩
  refine h ⟨f,g,ig,ne,?_⟩
  intro j
  obtain ⟨i,l,t'⟩ := e j
  exact ⟨i,l,fork_tie _ t'⟩

end Frame
end
end PL567
end

section
/- Conditioning preserves the upper bound for the increasing event that
there is a small rectangle with many distinct supplementary intermediates. -/
namespace PL567.Frame
open Finset
open scoped Classical
noncomputable section
variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U]
  {p : Frame U V} {q k r : ℕ}

omit [Fintype V] in
theorem fan_witness {z : Finset (Sym2 U)} (h : Crowd (p.Fan (p.B z)) k r) :
    ∃ f : Fin k → U, ∃ l : Fin r → (Fin k × Fin k),
      (∀ j, p.Apart (f (l j).1) (f (l j).2)) ∧
      Joint (fun j => p.W (f (l j).1) (f (l j).2)) z := by
  obtain ⟨f,g,ig,ne,e⟩ := h
  choose a b ha using e
  choose s hs hz he using (fun j => (ha j).2.witness)
  refine ⟨f,fun j => (a j,b j),fun j => (ha j).1,s,hs,?_,hz⟩
  intro i j nij
  have no (u v : Fin k) (e : s(f u,g i) = s(f v,g j)) : False := by
    rcases Sym2.eq_iff.mp e with d|d
    · exact nij (ig d.2)
    · exact ne u j d.1
  apply disjoint_left.mpr
  intro m hi hj
  have l : m = s(f (a i),g i) ∨ m = s(f (b i),g i) := by simpa using he i hi
  have r' : m = s(f (a j),g j) ∨ m = s(f (b j),g j) := by simpa using he j hj
  rcases l with l|l <;> rcases r' with r'|r' <;> exact no _ _ (l.symm.trans r')

omit [Fintype V] in
theorem fan_inc (p : Frame U V) (k r : ℕ) :
    Monotone (fun z => Crowd (p.Fan (p.B z)) k r) := by
  rintro z z' h ⟨f,g,ig,ne,e⟩
  refine ⟨f,g,ig,ne,?_⟩
  have b : p.B z ≤ p.B z' := fun _ _ a => ⟨a.1,h a.2⟩
  intro j
  obtain ⟨i,l,a,t⟩ := e j
  refine ⟨i,l,a,?_⟩
  rcases t with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact .inl ⟨u,b v⟩
  · exact .inr (.inl ⟨u,b v⟩)
  · exact .inr (.inr ⟨b u,b v⟩)

def fanCost (k r n q : ℕ) : ℝ := (n:ℝ)^k * (((k:ℝ)*k)^r * (1/(q:ℝ)^9)^r)

theorem Profile.fan_bound (h : p.Profile q) (hq : 64 ≤ q) (k r : ℕ) :
    cond p.trials (fun _ => Scale.supp q) p.forbid (fun z => Crowd (p.Fan (p.B z)) k r)
      ≤ fanCost k r (Fintype.card U) q := by
  let w := fun _ : Sym2 U => Scale.supp q
  have hp : Valid w := Scale.supp_valid hq
  let A := fun (f : Fin k → U) (l : Fin r → (Fin k × Fin k)) (z : Finset (Sym2 U)) =>
    (∀ j, p.Apart (f (l j).1) (f (l j).2)) ∧
      Joint (fun j => p.W (f (l j).1) (f (l j).2)) z
  have paid (f : Fin k → U) (l : Fin r → (Fin k × Fin k)) :
      pr p.trials w (A f l) ≤ (1/(q:ℝ)^9)^r := by
    refine pr_restrict hp _ _ (by positivity) ?_
    intro ad
    refine (joint hp _).trans ?_
    have b := prod_le_prod₀ (s:=univ) (fun j _ => sum_nonneg (fun c _ => cost_nn hp _ c))
      (fun j _ => h.w_cost hq (ad j))
    rw [prod_const,card_univ,Fintype.card_fin] at b
    exact b
  have first (f : Fin k → U) := union_const hp p.trials (A f) (paid f)
  have second := union_const hp p.trials (fun f z => ∃ l, A f l z) first
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Nat.cast_pow,Nat.cast_mul] at second
  exact (cond_increasing hp _ p.forbid (fan_inc p k r)).trans
    ((pr_mono hp (fun z _ s => fan_witness s)).trans second)

end
end PL567.Frame
end

section
/- The sizes of the two exceptional rectangle events tend to zero,
uniformly in the seed degree. -/
namespace PL567
open Finset Filter Scale
open scoped Classical
noncomputable section

def blockConst (k r : ℕ) := (Fintype.card (RandomBlock.Half r → RandomBlock.Half r):ℝ) *
  (k+1:ℝ)^(Fintype.card (RandomBlock.Half r))
def supConst (k r : ℕ) := ((k:ℝ)*k)^r

lemma spend {b : ℝ} {u v r q : ℕ} (hq : 1 ≤ (q:ℝ)) (hb : 1000*b ≤ (q:ℝ))
    (hu : u+1 ≤ v*r) :
    (q:ℝ)^u * (b * (1/(q:ℝ)^v)^r) ≤ 1/1000 := by
  have hp : (0:ℝ) < q := zero_lt_one.trans_le hq
  rw [div_pow,one_pow,←pow_mul,←mul_assoc,←mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (pow_pos hp _) (by norm_num : (0:ℝ)<1000)).mpr
  rw [one_mul]
  calc
    _ = (q:ℝ)^u * (1000*b) := by ring
    _ ≤ (q:ℝ)^u * q := mul_le_mul_of_nonneg_left hb (pow_nonneg hp.le _)
    _ ≤ _ := by rw [←pow_succ]; exact pow_le_pow_right₀ hq hu

namespace RandomBlock
lemma path_rewrite (q D k r : ℕ) :
    pathCost k r (n q) (rho q (n q) (mu q D)) =
      (q:ℝ)^(600*k) * (blockConst k r *
        ((n q:ℝ)*rho q (n q) (mu q D)^2)^r) := by
  have eq : Fintype.card (Half r) = 2*r := by simp [Half,mul_comm]
  unfold pathCost blockConst
  rw [eq,mul_pow,←pow_mul,show ((n q:ℝ)^k) = (q:ℝ)^(600*k) by
    rw [n,Nat.cast_pow,pow_mul]]
  simp only [mul_assoc,mul_left_comm,mul_comm]

lemma Size.paid {S V : Type} [Fintype S] [Fintype V] {q D : ℕ}
    (h : Size q D) (hS : Fintype.card S = q) (hV : Fintype.card V = n q)
    (hb : 1000 * blockConst K₁ K₂ ≤ (q:ℝ)) :
    cond (trials S V) (prob S V q D) (bad S V) (fun t => Crowd (Tie t) K₁ K₂) ≤
      1/1000 := by
  have hs := tie_bound (h.rates hS hV) K₁ K₂ (bad S V)
  rw [hS,hV,path_rewrite] at hs
  have hnr : n q * rho q (n q) (mu q D) ≤ D0 q := by
    rw [mul_comm]; exact (le_div_iff₀ h.np).mp h.rho_cap
  have h2 : (n q:ℝ)*rho q (n q) (mu q D)^2 ≤ 1 / (q:ℝ)^21 := by
    rw [pow_two,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right hnr h.rpos).trans h.collision21
  have he : 600*K₁+1 ≤ 21*K₂ := by decide
  have nn : 0 ≤ blockConst K₁ K₂ := by unfold blockConst; positivity
  exact hs.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg h.np.le (sq_nonneg _)) h2 K₂) nn)
    (pow_nonneg h.pos.le _)).trans (spend h.q1 hb he))

end RandomBlock

theorem Frame.Profile.paid {U V : Type} [Fintype U] [Fintype V] [DecidableEq U]
    {p : Frame U V} {q : ℕ} (h : p.Profile q) (hq : 64 ≤ q) (hu : Fintype.card U = N q)
    (hb : 1000 * supConst K₁ K₂ ≤ (q:ℝ)) :
    cond p.trials (fun _ => supp q) p.forbid (fun z => Crowd (p.Fan (p.B z)) K₁ K₂) ≤
      1/1000 := by
  have hs := h.fan_bound hq K₁ K₂
  rw [hu,Frame.fanCost,N_eq,Nat.cast_pow,←pow_mul] at hs
  have hg : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have he : 672*K₁+1 ≤ 9*K₂ := by decide
  exact hs.trans (spend hg hb he)

theorem crowd_budget : ∀ᶠ q : ℕ in atTop,
    1000 * blockConst K₁ K₂ ≤ (q:ℝ) ∧ 1000 * supConst K₁ K₂ ≤ (q:ℝ) :=
  (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _))

end
end PL567
end

section
/- Proposition 5.3 and the deterministic part of Lemma 6.3, Liu §§5.3, 6.4. -/
namespace PL567
open Finset
open scoped Classical
noncomputable section
namespace Scale

lemma floor_enough {q : ℕ} (hq : 64 ≤ q) : q^75 ≤ h q := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  unfold h
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity),Nat.cast_pow,← pow_add,← Real.rpow_natCast]
  exact (monotone_pow hq (by norm_num [eta] : (↑(75+5:ℕ):ℝ) ≤ 336-eta)).trans (x_le q)

lemma rare_floor {q : ℕ} (hq : 10^12 ≤ q) : R₀*(q^2 * M q) ≤ h q := by
  rw [M_eq,← pow_add]
  have h0 : R₀ ≤ q := le_trans (by decide) hq
  exact (Nat.mul_le_mul_right _ h0).trans (le_trans (by rw [← pow_succ'])
    (floor_enough (by omega)))

end Scale

namespace Frame
variable {U V : Type} {p p' : Frame U V} {q : ℕ} {x y : U} {w : V} {X Y : Finset U}
variable {σ : Equiv.Perm U} {G : SimpleGraph U}

def Pass (p : Frame U V) (G : SimpleGraph U) (O : U → U → Prop) (q : ℕ)
    (σ : Equiv.Perm U) : Prop :=
  ∀ w (X Y : Finset U), Scale.h q ≤ X.card → Scale.h q ≤ Y.card →
    (∀ x ∈ X, p.Nbr w x) → (∀ y ∈ Y, p.Nbr w y) → Disjoint X Y →
    (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → O (σ x) (σ y)) →
      ∃ x ∈ X, ∃ y ∈ Y, p.Through w x y

lemma Blocked.except (h : p.Blocked G x y) : p.Except G (fun _ => True) x y := by
  by_cases a : p.Apart x y
  · rcases h with hn | ⟨v,⟨hx,hy⟩|⟨hx,hy⟩⟩ | ⟨v,hv⟩
    · exact False.elim (hn a)
    · exact .inr (.inl ⟨v,trivial,a.1,a.2,hx.f,hy⟩)
    · exact .inr (.inl ⟨v,trivial,a.1,a.2,hy,hx.f⟩)
    · exact .inr (.inr ⟨v,trivial,a,hv⟩)
  · exact .inl a

lemma common_candidate (nx : p.Nbr w x) (ny : p.Nbr w y) (h : ¬p.Through w x y)
    (e : ¬p.Except ⊥ (fun v => v≠w) x y) : p.Candidate x y := by
  have a : p.Apart x y := by
    by_contra hn
    exact e (.inl hn)
  have key : ∀ u, p.Link x u → p.Link y u → p.label u = w := by
    intro u hx hy
    by_contra hn
    exact e (.inr (.inl ⟨_,hn,a.1,a.2,hx.f,hy.f⟩))
  refine ⟨a,⟨w,nx,ny⟩,?_,?_,?_⟩
  · rintro ⟨u,hx,hy⟩
    exact h ⟨u,key u (.inl hx) (.inl hy),hx,hy⟩
  · rintro ⟨u,hx,hy⟩
    have he := key u (.inl hx) (.inr hy)
    exact (p.page hy.symm).2 (he.symm ▸ ny)
  · rintro ⟨u,hy,hx⟩
    have he := key u (.inr hx) (.inl hy)
    exact (p.page hx.symm).2 (he.symm ▸ nx)

lemma pairs_perm (σ : Equiv.Perm U) (X Y : Finset U) (R : U → U → Prop) :
    pairs X Y (fun x y => R (σ x) (σ y)) =
      pairs (X.map σ.toEmbedding) (Y.map σ.toEmbedding) R := by
  rw [pairs.sum,pairs.sum,sum_map]
  refine sum_congr rfl fun x _ => ?_
  rw [filter_map,card_map]
  rfl

variable [Fintype U] [Fintype V]

lemma Profile.rare (s : p.Profile q) (hq : 10^12 ≤ q) (hx : Scale.h q ≤ X.card)
    (nx : ∀ x ∈ X, p.F w x) :
    p.Small (fun v => v ≠ w) X := by
  intro v hv
  have hs : X.filter (p.F v) ⊆ X.filter (fun x => p.F v x ∧ p.F w x) := by
    intro x hm
    obtain ⟨m,f⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨m,f,nx x m⟩
  exact (Nat.mul_le_mul_left _ ((card_le_card hs).trans (s.meet hv X))).trans
    ((Scale.rare_floor hq).trans hx)

omit [Fintype V] in
lemma other_small (hq : 10^12 ≤ q) (m : Position.Meet p p' q σ) (hx : Scale.h q ≤ X.card)
    (nx : ∀ x ∈ X, p.F w x) : p'.Small (fun _ => True) (X.map σ.toEmbedding) := by
  intro v _
  have hs : X.filter (fun x => p'.F v (σ x)) ⊆
      univ.filter (fun x => p.F w x ∧ p'.F v (σ x)) := by
    intro x hm
    obtain ⟨h,f⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_univ _,nx x h,f⟩
  rw [filter_map,card_map,card_map]
  have he := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)).trans (m w v)
  rw [le_div_iff₀ (by exact_mod_cast (show 0<q by omega)),mul_comm] at he
  have hu : q*(X.filter fun x => p'.F v (σ x)).card ≤ Scale.h q := by exact_mod_cast he
  exact le_trans (Nat.mul_le_mul_right _ (le_trans (by decide : R₀ ≤ 10^12) hq)) (hu.trans hx)

lemma Profile.free_pairs (s : p.Profile q) (hq : 10^12 ≤ q)
    (mix : p.Mixed ⊥ (Scale.h q)) (mix' : p'.Mixed G (Scale.h q))
    (m : Position.Meet p p' q σ) (hx : Scale.h q ≤ X.card) (hy : Scale.h q ≤ Y.card)
    (nx : ∀ x ∈ X, p.Nbr w x) (ny : ∀ y ∈ Y, p.Nbr w y)
    (hr : ∀ x ∈ X, ∀ y ∈ Y, ¬p.Through w x y) :
    X.card*Y.card ≤ 2*pairs X Y (fun x y => p.Candidate x y ∧ ¬p'.Blocked G (σ x) (σ y)) := by
  let A := p.Except ⊥ (fun v => v≠w)
  let D := fun x y => p'.Except G (fun _ => True) (σ x) (σ y)
  let R := fun x y => p.Candidate x y ∧ ¬p'.Blocked G (σ x) (σ y)
  have fx : ∀ x ∈ X, p.F w x := fun x e => (nx x e).f
  have fy : ∀ y ∈ Y, p.F w y := fun y e => (ny y e).f
  have ha : 20*pairs X Y A ≤ X.card * Y.card :=
    mix X Y _ hx hy (s.rare hq hx fx) (s.rare hq hy fy)
  have hd : 20*pairs X Y D ≤ X.card * Y.card := by
    have he := mix' (X.map σ.toEmbedding) (Y.map σ.toEmbedding) _ (by simpa) (by simpa)
      (other_small hq m hx fx) (other_small hq m hy fy)
    rw [card_map,card_map,← pairs_perm] at he
    exact he
  have hcard : pairs X Y (fun _ _ => True) = X.card*Y.card := by simp [pairs]
  have hsub : X.card*Y.card ≤ pairs X Y A + (pairs X Y D + pairs X Y R) := by
    rw [← hcard]
    apply le_trans _ ((pairs.union X Y A (fun x y => D x y ∨ R x y)).trans
      (Nat.add_le_add_left (pairs.union X Y D R) _))
    refine pairs.mono ?_
    intro x hx' y hy' _
    by_cases h : A x y
    · exact .inl h
    right
    by_cases b : p'.Blocked G (σ x) (σ y)
    · exact .inl b.except
    · exact .inr ⟨common_candidate (nx x hx') (ny y hy') (hr x hx' y hy') h,b⟩
  change X.card*Y.card ≤ 2*pairs X Y R
  omega
end Frame
end
end PL567
end

section
namespace PL567.Scale
open Finset
noncomputable section
variable {q : ℕ}

lemma h_pos (hq : 64 ≤ q) : 0 < h q :=
  lt_of_lt_of_le (pow_pos (by omega : 0<q) _) (floor_enough hq)

lemma xi_small (hq : 64 ≤ q) : 1/(q:ℝ)^9 ≤ 1/32 :=
  one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num)
    (pow_le_pow_left₀ (by norm_num) (show (64:ℝ) ≤ q by exact_mod_cast hq) 9))

lemma lower_mu (hq : 64 ≤ q) : (q:ℝ) ≤ 2*(h q:ℝ)*supp q := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have ht : (0:ℝ)<t q := hp.trans_le ((x_ge_q (by omega)).trans (x_le q))
  have h1 : (1:ℝ) ≤ h q := by exact_mod_cast h_pos hq
  have hf : (t q:ℝ) / (q:ℝ)^5 < (h q:ℝ) + 1 := Nat.lt_floor_add_one _
  have he : (t q:ℝ) / (q:ℝ)^5 ≤ 2 * h q := by linarith only [h1,hf]
  rw [div_le_iff₀ (by positivity)] at he
  rw [supp,← mul_div_assoc,le_div_iff₀ ht]
  linarith only [mul_le_mul_of_nonneg_left he hp.le]

lemma mu_strong (hq : 64 ≤ q) {k : ℕ} (hk : h q*h q ≤ 2*k) :
    (q:ℝ) * (h q:ℝ) / 4 ≤ (k:ℝ) * supp q := by
  have he : (h q:ℝ)*(h q:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ supp q by unfold supp;positivity),
    mul_le_mul_of_nonneg_right (lower_mu hq) (Nat.cast_nonneg (α:=ℝ) (h q))]

lemma exp_large (hq : 10^12 ≤ q) :
    100 * (N q:ℝ)^2 ≤ Real.exp ((q:ℝ)/64) := by
  have h : (10:ℝ)^12 ≤ q := by exact_mod_cast hq
  have hp : (1:ℝ) ≤ q := by linarith
  have hq' : (q:ℝ) ≤ ((q:ℝ) / 192000)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) q),
      Nat.cast_nonneg (α:=ℝ) q]
  have hu : (q:ℝ) ≤ Real.exp ((q:ℝ)/192000)^2 :=
    hq'.trans (pow_le_pow_left₀ (by positivity)
      (le_trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) (Real.add_one_le_exp _)) _)
  calc
    _ ≤ (q:ℝ)^1500 := by
      rw [N_eq,Nat.cast_pow,← pow_mul]
      exact le_trans (mul_le_mul_of_nonneg_right (show (100:ℝ) ≤ q by linarith) (by positivity))
        (by rw [← pow_succ'];exact pow_le_pow_right₀ hp (by decide))
    _ ≤ (Real.exp ((q:ℝ)/192000)^2)^1500 := pow_le_pow_left₀ (by positivity) hu _
    _ = _ := by rw [← pow_mul,← Real.exp_nat_mul];congr 1;norm_num;ring

lemma pass_estimate (hq : 10^12 ≤ q) :
    ((N q:ℝ)^(h q))^2 * Real.exp (-((q:ℝ)*(h q:ℝ)/64)) ≤ 1/100 := by
  have hp : 0 < h q := h_pos (by omega)
  have he := pow_le_pow_left₀ (by positivity) (exp_large hq) (h q)
  rw [mul_pow,← Real.exp_nat_mul] at he
  rw [Real.exp_neg,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<100)).mpr
  rw [one_mul, mul_comm _ (100:ℝ),← pow_mul,Nat.mul_comm,pow_mul]
  have hh : (100:ℝ) ≤ 100^(h q) := le_self_pow₀ (by norm_num) hp.ne'
  rw [show (q:ℝ) * (h q:ℝ)/64 = (h q:ℝ) * ((q:ℝ)/64) by ring]
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans he

end
end PL567.Scale
end

section
/- Lemma 6.3 of Liu.  The tested edge set depends on X,Y only, not on
   the witness label, so there is no need to pay for a union over labels. -/

namespace PL567.Frame
open Finset
open scoped Classical
noncomputable section
variable {U V : Type} [DecidableEq U] {p p' : Frame U V} {q : ℕ}
  {X Y : Finset U} {σ : Equiv.Perm U} {G : SimpleGraph U}

def aims (p : Frame U V) (O : U → U → Prop) (σ : Equiv.Perm U) (X Y : Finset U) :
    Finset (Sym2 U) :=
  ((X ×ˢ Y).filter fun u => p.Candidate u.1 u.2 ∧ ¬O (σ u.1) (σ u.2)).image
    fun u => s(u.1,u.2)

def Miss (p : Frame U V) (O : U → U → Prop) (σ : Equiv.Perm U) (q : ℕ)
    (T : Finset U × Finset U) (z : Finset (Sym2 U)) : Prop :=
  Scale.h q * Scale.h q ≤ 2 * (p.aims O σ T.1 T.2).card ∧
    (z ∩ p.aims O σ T.1 T.2).card = 0

lemma aims_card (p : Frame U V) (O : U → U → Prop) (σ : Equiv.Perm U) (hd : Disjoint X Y) :
    (p.aims O σ X Y).card = pairs X Y (fun x y => p.Candidate x y ∧ ¬O (σ x) (σ y)) := by
  unfold aims pairs
  rw [card_image_of_injOn]
  · congr 1
    ext v; simp
  intro u hu v hv e
  rcases Sym2.eq_iff.mp e with ⟨a,b⟩|⟨a,_⟩
  · exact Prod.ext a b
  · have h1 := (mem_product.mp (mem_filter.mp hu).1).1
    have h2 := (mem_product.mp (mem_filter.mp hv).1).2
    exact False.elim (disjoint_left.mp hd h1 (a.symm ▸ h2))

variable [Fintype U] [Fintype V]

omit [Fintype V] in
lemma aims_sub (p : Frame U V) (O : U → U → Prop) (σ : Equiv.Perm U) (X Y : Finset U) :
    p.aims O σ X Y ⊆ p.trials := by
  intro b hb
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
  exact mem_trials.mpr (mem_filter.mp hu).2.1

lemma Profile.miss_cost (s : p.Profile q) (hq : 64 ≤ q) (O : U → U → Prop)
    (σ : Equiv.Perm U) (T : Finset U × Finset U) :
    cond p.trials (fun _ => Scale.supp q) p.forbid (p.Miss O σ q T) ≤
      Real.exp (-((q:ℝ)*(Scale.h q:ℝ)/64)) := by
  have hp : Valid (fun _ : Sym2 U => Scale.supp q) := Scale.supp_valid hq
  let I := p.aims O σ T.1 T.2
  by_cases hk : Scale.h q * Scale.h q ≤ 2 * I.card
  · have hμ : (q:ℝ)*(Scale.h q:ℝ)/4 ≤ ∑ _i ∈ I, Scale.supp q := by
      rw [sum_const,nsmul_eq_mul]
      exact Scale.mu_strong hq hk
    refine le_trans ?_ ((cond_lower hp (s.supp_budget hq) (Scale.xi_small hq)
      (show I ⊆ p.trials from aims_sub _ _ _ _ _)).trans
      (Real.exp_le_exp.mpr (by linarith only [hμ])))
    unfold cond
    refine div_le_div_of_nonneg_right (pr_mono hp ?_) (pr_nn hp _ _)
    intro z _ h
    refine ⟨?_,h.2⟩
    change ((z ∩ I).card:ℝ) < _
    rw [show (z ∩ I).card=0 from h.1.2,Nat.cast_zero]
    have h1 := Scale.h_pos hq
    have h2 : 0 < q := by omega
    linarith only [hμ,show 0 < (q:ℝ)*(Scale.h q:ℝ) by positivity]
  · have hf : p.Miss O σ q T = fun _ => False := by
      funext z
      exact propext ⟨fun h => hk h.1,False.elim⟩
    rw [hf]
    simp [cond,pr,avg,(Real.exp_pos _).le]

lemma Profile.failure_set (s : p.Profile q) (hq : 10^12 ≤ q)
    (mix : p.Mixed ⊥ (Scale.h q)) (mix' : p'.Mixed G (Scale.h q))
    (m : Position.Meet p p' q σ) (z : Finset (Sym2 U))
    (e : ¬p.Pass (p.B z) (p'.Blocked G) q σ) :
    ∃ T ∈ (univ.powersetCard (Scale.h q) ×ˢ univ.powersetCard (Scale.h q)),
      p.Miss (p'.Blocked G) σ q T z := by
  unfold Pass at e
  push Not at e
  obtain ⟨w,X,Y,hx,hy,nx,ny,hd,ho,hr⟩ := e
  obtain ⟨A,ha,ca⟩ := exists_subset_card_eq hx
  obtain ⟨B,hb,cb⟩ := exists_subset_card_eq hy
  refine ⟨(A,B),mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,ca⟩,mem_powersetCard.mpr ⟨subset_univ _,cb⟩⟩,?_,?_⟩
  · have hf := s.free_pairs hq mix mix' m ca.ge cb.ge
      (fun x h => nx x (ha h)) (fun y h => ny y (hb h))
      (fun x h y j => hr x (ha h) y (hb j))
    rw [ca,cb,← aims_card _ _ _ (Disjoint.mono ha hb hd)] at hf
    exact hf
  · apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem ?_
    intro b hh
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hh
    obtain ⟨⟨x,y⟩,hu,rfl⟩ := mem_image.mp h₂
    obtain ⟨hxy,c,nb⟩ := mem_filter.mp hu
    obtain ⟨ax,by'⟩ := mem_product.mp hxy
    exact nb (ho x (ha ax) y (hb by') ⟨c,h₁⟩)

lemma Profile.pass_cost (s : p.Profile q) (hq : 10^12 ≤ q)
    (hu : Fintype.card U=Scale.N q) (mix : p.Mixed ⊥ (Scale.h q))
    (mix' : p'.Mixed G (Scale.h q)) (m : Position.Meet p p' q σ) :
    cond p.trials (fun _ => Scale.supp q) p.forbid
      (fun z => ¬p.Pass (p.B z) (p'.Blocked G) q σ) ≤ 1/100 := by
  let S := (univ : Finset U).powersetCard (Scale.h q)
  have h64 : 64 ≤ q := by omega
  have hp : Valid (fun _ : Sym2 U => Scale.supp q) := Scale.supp_valid h64
  have hc : (S.card:ℝ) ≤ (Scale.N q:ℝ)^(Scale.h q) := by
    unfold S
    rw [card_powersetCard,card_univ,hu]
    exact_mod_cast Nat.choose_le_pow _ _
  refine le_trans ?_ ((cond_union hp p.trials p.forbid (S ×ˢ S)
    (p.Miss (p'.Blocked G) σ q)).trans ?_)
  · unfold cond
    apply div_le_div_of_nonneg_right _ (pr_nn hp _ _)
    exact pr_mono hp (fun z _ he => ⟨s.failure_set hq mix mix' m z he.1,he.2⟩)
  · refine le_trans (sum_le_sum (fun T _ => s.miss_cost h64 _ _ T)) ?_
    rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,← sq]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2)
      (Real.exp_pos _).le).trans (Scale.pass_estimate hq)

end
end PL567.Frame
end
