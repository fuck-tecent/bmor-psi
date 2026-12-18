import Conjectures.Erdos.P813.Group01

section
/- P. Liu, Erdős 567, Lemma 6.2, second paragraph. We work with
   ordered pairs and a general minimum-degree seed. -/

namespace PL567.RandomBlock
open Finset SimpleGraph Scale
open scoped Classical
noncomputable section

variable {S V : Type} [Fintype S] [Fintype V] {w μ : ℝ} {q D : ℕ}
    {i : S ↪ V} {x y z : V}

def activeEdge (G : SimpleGraph S) (i : S ↪ V) (x y : V) : Prop :=
  ∃ u v, G.Adj u v ∧ i u = x ∧ i v = y

def through (G : SimpleGraph S) (x y : V) : Finset (S ↪ V) :=
  univ.filter fun i => activeEdge G i x y

def exactPair (G : SimpleGraph S) (L : Finset V) (x y : V) : Finset (S ↪ V) :=
  univ.filter fun i => activeEdge G i x y ∧ labels S i ∩ L ⊆ {x,y}

def target (G : SimpleGraph S) (L : Finset V) (P : Finset (V × V)) : Finset (S ↪ V) :=
  univ.filter fun i => ∃ e ∈ P, activeEdge G i e.1 e.2 ∧ labels S i ∩ L ⊆ {e.1,e.2}

variable {G : SimpleGraph S} {L : Finset V} {P : Finset (V × V)}

lemma mem_through : i ∈ through G x y ↔ activeEdge G i x y := by simp [through]

lemma mem_exact : i ∈ exactPair G L x y ↔ activeEdge G i x y ∧ labels S i ∩ L ⊆ {x,y} :=
  by simp [exactPair]

lemma mem_target : i ∈ target G L P ↔ ∃ e ∈ P, i ∈ exactPair G L e.1 e.2 := by
  simp [target,mem_exact]

omit [Fintype S] [Fintype V] in
lemma activeEdge.ne (e : activeEdge G i x y) : x ≠ y := by
  obtain ⟨u,v,h,rfl,rfl⟩ := e
  exact i.injective.ne h.ne

omit [Fintype V] in
lemma activeEdge.both (e : activeEdge G i x y) : x ∈ labels S i ∧ y ∈ labels S i := by
  obtain ⟨u,v,h,rfl,rfl⟩ := e
  exact ⟨(mem_labels S).mpr ⟨u,rfl⟩,(mem_labels S).mpr ⟨v,rfl⟩⟩

lemma edge_symm (G : SimpleGraph S) (hxy : x ≠ y) (hxz : x ≠ z) :
    (through G x y).card = (through G x z).card := by
  let σ := Equiv.swap y z
  let f := fun e : S ↪ V => e.trans σ.toEmbedding
  have hf (e : S ↪ V) : f (f e) = e := by
    ext u
    exact Equiv.swap_apply_self y z _
  have hs : σ x = x := Equiv.swap_apply_of_ne_of_ne hxy hxz
  have hm (e : S ↪ V) (v : S) : f e v = σ (e v) := rfl
  refine Finset.card_bij' (fun e _ => f e) (fun e _ => f e) ?_ ?_
    (fun e _ => hf e) (fun e _ => hf e)
  · intro e he
    obtain ⟨u,v,hu,eu,ev⟩ := mem_through.mp he
    exact mem_through.mpr ⟨u,v,hu,by rw [hm,eu,hs],by rw [hm,ev]; simp [σ]⟩
  · intro e he
    obtain ⟨u,v,hu,eu,ev⟩ := mem_through.mp he
    exact mem_through.mpr ⟨u,v,hu,by rw [hm,eu,hs],by rw [hm,ev]; simp [σ]⟩

lemma edge_average (hxy : x ≠ y) (hd : ∀ u, D ≤ (univ.filter (G.Adj u)).card) :
    D * (contain S {x}).card ≤ Fintype.card V * (through G x y).card := by
  calc
    _ = ∑ _ ∈ contain S {x}, D := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ contain S {x}, ∑ z : V, if activeEdge G i x z then (1:ℕ) else 0 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨u,hu⟩ := (mem_labels S).mp (mem_star.mp hi)
      rw [sum_boole,Nat.cast_id]
      refine (hd u).trans ?_
      rw [←card_map (f:=i)]
      refine card_le_card ?_
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
      exact mem_filter.mpr ⟨mem_univ _,u,v,(mem_filter.mp hv).2,hu,rfl⟩
    _ ≤ ∑ _ : V, (through G x y).card := by
      rw [sum_comm]
      apply sum_le_sum
      intro z _
      rw [sum_boole,Nat.cast_id]
      by_cases hxz : x = z
      · subst z
        have he : ((contain S {x}).filter fun i => activeEdge G i x x) = ∅ :=
          eq_empty_of_forall_notMem fun i hi => (mem_filter.mp hi).2.ne rfl
        rw [he,card_empty]; exact Nat.zero_le _
      · rw [edge_symm G hxy hxz]
        exact card_le_card (fun i hi => mem_through.mpr (mem_filter.mp hi).2)
    _ = _ := by simp

lemma Rates.edge_mass (r : Rates S V w μ) (hxy : x ≠ y)
    (hd : ∀ u, D ≤ (univ.filter (G.Adj u)).card) :
    (D:ℝ) * μ / Fintype.card V ≤ ∑ _ ∈ through G x y, w := by
  have hn : (0:ℝ) < Fintype.card V := by
    exact_mod_cast (show 0 < Fintype.card V from lt_of_lt_of_le
      (lt_of_lt_of_le (by decide : 0 < 2) r.seed) r.size)
  have ho := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (edge_average hxy hd)) r.nn
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc,←mass_card,r.point] at ho
  rw [div_le_iff₀ hn,sum_const,nsmul_eq_mul,mul_comm _ (Fintype.card V:ℝ)]
  exact ho

lemma Rates.triple_mass (r : Rates S V w μ) (hxy : x ≠ y) (hz : z ∉ ({x,y}:Finset V)) :
    mass S w {z,x,y} ≤ ((Fintype.card S:ℝ) / Fintype.card V)^2 * μ := by
  let q := Fintype.card S
  let n := Fintype.card V
  have hn : (0:ℝ) < n := by
    exact_mod_cast (show 0 < Fintype.card V from lt_of_lt_of_le
      (lt_of_lt_of_le (by decide : 0 < 2) r.seed) r.size)
  have hv := r.pair_le x y
  rw [pair,ite_eq_left hxy] at hv
  have hm : mass S w {x,y} ≤ q * μ / n :=
    hv.trans (rho_le r.seed r.size (zero_le_one.trans r.mean))
  have hb : ((q:ℝ)-1) / ((n:ℝ)-1) ≤ q / (n:ℝ) := by
    simpa [rho,q,n] using rho_le r.seed r.size (zero_le_one : (0:ℝ) ≤ 1)
  refine (mass_ratio S r.nn r.seed r.size (insert_nonempty _ _) hz).trans ?_
  refine (mul_le_mul hb hm (mass_nn S r.nn _) (by positivity)).trans ?_
  rw [←div_mul_eq_mul_div,pow_two,mul_assoc]

lemma Rates.through_loss (r : Rates S V w μ) (G : SimpleGraph S) (L : Finset V) (hxy : x ≠ y) :
    (∑ _ ∈ through G x y, w) ≤ (∑ _ ∈ exactPair G L x y, w) +
      (L.card:ℝ) * (((Fintype.card S:ℝ) / Fintype.card V)^2 * μ) := by
  let A := through G x y
  let K := L \ {x,y}
  let v := ((Fintype.card S:ℝ) / Fintype.card V)^2 * μ
  let R := fun i : S ↪ V => ∃ z ∈ K, i ∈ contain S {z,x,y}
  have hu : ∑ _ ∈ A, w = bill A (fun _ => w) (fun i => i ∈ exactPair G L x y ∨ R i) := by
    apply charge_full
    intro i hi
    have he := mem_through.mp hi
    by_cases hb : labels S i ∩ L ⊆ {x,y}
    · exact .inl (mem_exact.mpr ⟨he,hb⟩)
    · obtain ⟨z,hz,hz'⟩ := not_subset.mp hb
      obtain ⟨hz₁,hz₂⟩ := mem_inter.mp hz
      exact .inr ⟨z,mem_sdiff.mpr ⟨hz₂,hz'⟩,(mem_contain S).mpr
        (insert_subset_iff.mpr ⟨hz₁,insert_subset_iff.mpr ⟨he.both.1,singleton_subset_iff.mpr he.both.2⟩⟩)⟩
  refine hu.le.trans (charge_or (fun _ => r.nn)
    (bill_mem (f:=fun _ => w) (fun _ => r.nn) A (exactPair G L x y)) ?_)
  have hv : 0 ≤ v := mul_nonneg (sq_nonneg _) (zero_le_one.trans r.mean)
  have hk : ∑ _ ∈ K, v ≤ (L.card:ℝ) * v := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) hv
  refine le_trans ?_ hk
  refine charge (s:=A) (J:=K) (Q:=fun z i => i ∈ contain S {z,x,y})
    (g:=fun _ => v) (fun _ => r.nn) ?_
  intro z hz
  exact (bill_mem (f:=fun _ => w) (fun _ => r.nn) A (contain S {z,x,y})).trans
    (r.triple_mass hxy (mem_sdiff.mp hz).2)

omit [Fintype V] in
lemma Size.spare (h : Size q D) (hL : L.card ≤ t q) :
    2 * (L.card:ℝ) * (q:ℝ)^2 ≤ (n q:ℝ) := by
  have hx : Scale.x q ≤ (q:ℝ)^336 := by
    unfold Scale.x
    rw [←Real.rpow_natCast _ 336]
    exact Real.rpow_le_rpow_of_exponent_le h.q1 (by norm_num [eta])
  have ht : (L.card:ℝ) ≤ 2 * (q:ℝ)^336 :=
    (Nat.cast_le.mpr hL).trans ((t_le_two (by have := h.seed;omega)).trans
      (mul_le_mul_of_nonneg_left hx (by norm_num)))
  unfold n
  rw [Nat.cast_pow]
  calc
    _ ≤ 2 * (2 * (q:ℝ)^336) * (q:ℝ)^2 := by gcongr
    _ = 4 * (q:ℝ)^338 := by rw [show 338 = 336 + 2 by decide,pow_add]; ring
    _ ≤ (q:ℝ) * (q:ℝ)^338 := mul_le_mul_of_nonneg_right h.q4 (by positivity)
    _ = (q:ℝ)^339 := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h.q1 (by decide)

lemma Size.mu_identity (h : Size q D) : (D:ℝ) * mu q D = d q := by
  have hd : (0:ℝ) < D := by exact_mod_cast (by have := h.degree;omega : 0 < D)
  rw [mu,mul_div_cancel₀ _ hd.ne']

lemma Size.exact_lower (h : Size q D) (hS : Fintype.card S = q) (hV : Fintype.card V = n q)
    (hd : ∀ u, D ≤ (univ.filter (G.Adj u)).card) (hL : L.card ≤ t q) (hxy : x ≠ y) :
    d q / (2 * (n q:ℝ)) ≤ ∑ _ ∈ exactPair G L x y, intensity S V (mu q D) := by
  have r := h.rates hS hV
  have hv := (r.edge_mass hxy hd).trans (r.through_loss G L hxy)
  rw [hS,hV,h.mu_identity] at hv
  have ht : (L.card:ℝ) * (((q:ℝ) / n q)^2 * mu q D) ≤ d q / (2 * (n q:ℝ)) := by
    have hd' : (1:ℝ) ≤ D := by exact_mod_cast (by have := h.degree;omega : 1 ≤ D)
    have hn := h.np
    have hm := zero_le_one.trans h.mean
    have hu := mul_le_mul_of_nonneg_right (h.spare hL) hm
    have hw := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hm hd') hn.le
    rw [←h.mu_identity]
    field_simp
    linarith only [hu,hw]
  rw [show d q / (2*(n q:ℝ)) = (d q / n q)/2 by ring] at ht ⊢
  linarith only [ht,hv]

lemma at_most_two (G : SimpleGraph S) (hP : ∀ e ∈ P, e.1 ∈ L ∧ e.2 ∈ L)
    (i : S ↪ V) :
    (P.filter fun e => i ∈ exactPair G L e.1 e.2).card ≤ 2 := by
  let K := P.filter fun e => i ∈ exactPair G L e.1 e.2
  by_cases he : K.Nonempty
  · obtain ⟨e,he⟩ := he
    have he' := (mem_exact.mp (mem_filter.mp he).2).2
    have hs : K ⊆ {e,e.swap} := by
      intro u hu
      obtain ⟨hp,hm⟩ := mem_filter.mp hu
      have h := (mem_exact.mp hm).1
      have h₁ := he' (mem_inter.mpr ⟨h.both.1,(hP u hp).1⟩)
      have h₂ := he' (mem_inter.mpr ⟨h.both.2,(hP u hp).2⟩)
      simp only [mem_insert,mem_singleton] at h₁ h₂ ⊢
      rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
      · exact (h.ne (h₁.trans h₂.symm)).elim
      · exact .inl (Prod.ext h₁ h₂)
      · exact .inr (Prod.ext h₁ h₂)
      · exact (h.ne (h₁.trans h₂.symm)).elim
    exact (card_le_card hs).trans card_le_two
  · change K.card ≤ 2
    rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    decide

lemma pair_sum_le (G : SimpleGraph S) (hP : ∀ e ∈ P, e.1 ∈ L ∧ e.2 ∈ L) (hw : 0 ≤ w) :
    (∑ e ∈ P, ∑ _ ∈ exactPair G L e.1 e.2, w) ≤ 2 * ∑ _ ∈ target G L P, w := by
  have h (e : V × V) : (∑ _ ∈ exactPair G L e.1 e.2, w) =
      ∑ i : S ↪ V, if i ∈ exactPair G L e.1 e.2 then w else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  have h' : (∑ _ ∈ target G L P, w) =
      ∑ i : S ↪ V, if i ∈ target G L P then w else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [h,h']
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i hi => ?_
  by_cases hu : i ∈ target G L P
  · rw [ite_eq_left hu,←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast at_most_two G hP i) hw
  · have hn (e : V × V) (he : e ∈ P) : i ∉ exactPair G L e.1 e.2 :=
      fun hx => hu (mem_target.mpr ⟨e,he,hx⟩)
    rw [ite_eq_right hu,mul_zero]
    exact le_of_eq (sum_eq_zero fun e he => ite_eq_right (hn e he))

theorem Size.expectation (h : Size q D) (hS : Fintype.card S = q) (hV : Fintype.card V = n q)
    (hd : ∀ u, D ≤ (univ.filter (G.Adj u)).card) (hL : L.card ≤ t q)
    (hP : ∀ e ∈ P, e.1 ∈ L ∧ e.2 ∈ L) (hne : ∀ e ∈ P, e.1 ≠ e.2) :
    P.card * d q / (4 * (n q:ℝ)) ≤ ∑ i ∈ target G L P, prob S V q D i := by
  have hx := (sum_le_sum (s:=P) fun e he =>
    h.exact_lower hS hV hd hL (hne e he)).trans (pair_sum_le G hP (h.rates hS hV).nn)
  rw [sum_const,nsmul_eq_mul] at hx
  unfold prob bern
  rw [show P.card * d q / (4 * (n q:ℝ)) = P.card * (d q / (2 * (n q:ℝ))) / 2 by ring]
  linarith only [hx]

theorem Size.target_tail (h : Size q D) (hS : Fintype.card S = q) (hV : Fintype.card V = n q)
    (hd : ∀ u, D ≤ (univ.filter (G.Adj u)).card) (hL : L.card ≤ t q)
    (hP : ∀ e ∈ P, e.1 ∈ L ∧ e.2 ∈ L) (hne : ∀ e ∈ P, e.1 ≠ e.2) :
    cond (trials S V) (prob S V q D) (bad S V)
      (fun U => ((U ∩ target G L P).card:ℝ) < P.card * d q / (8 * (n q:ℝ))) ≤
      Real.exp (-(P.card * d q) / (64 * (n q:ℝ))) := by
  have hv : Valid (prob S V q D) := (h.rates hS hV).valid
  have he := h.expectation hS hV hd hL hP hne
  have hh := cond_lower hv (h.budget hS hV) h.fee32
    (show target G L P ⊆ trials S V from subset_univ _)
  refine le_trans ?_ (hh.trans (Real.exp_le_exp.mpr ?_))
  · unfold cond
    refine div_le_div_of_nonneg_right (pr_mono hv ?_) (pr_nn hv _ _)
    intro U _ hu
    refine ⟨hu.1.trans_le ?_,hu.2⟩
    rw [show P.card * d q / (8 * (n q:ℝ)) = (P.card * d q / (4 * (n q:ℝ))) / 2 by ring]
    exact div_le_div_of_nonneg_right he (by norm_num)
  · rw [show -(P.card * d q) / (64 * (n q:ℝ)) = -(P.card * d q / (4 * (n q:ℝ))) / 16 by ring]
    exact div_le_div_of_nonneg_right (neg_le_neg he) (by norm_num)

end
end PL567.RandomBlock
end

section
/- Finite probability distributions and elementary operations. -/
namespace PL567
open Finset
open scoped Classical
noncomputable section

structure Law (A : Type) [Fintype A] where
  prob : A → ℝ
  nn : ∀ a, 0 ≤ prob a
  mass : ∑ a, prob a = 1

namespace Law
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

def E (D : Law A) (f : A → ℝ) : ℝ := ∑ a, D.prob a * f a

def P (D : Law A) (F : A → Prop) : ℝ := D.E fun a => if F a then 1 else 0

theorem E_const (D : Law A) (r : ℝ) : D.E (fun _ => r) = r := by
  rw [E,← sum_mul,D.mass,one_mul]

theorem E_add (D : Law A) (f g : A → ℝ) :
    D.E (fun a => f a + g a) = D.E f + D.E g := by
  simp only [E,mul_add,sum_add_distrib]

theorem E_scale (D : Law A) (c : ℝ) (g : A → ℝ) :
    D.E (fun a => c * g a) = c * D.E g := by
  unfold E
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm .. 

theorem E_mono {D : Law A} {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    D.E f ≤ D.E g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (D.nn _)

theorem E_comm (D : Law A) (M : Law B) (f : A → B → ℝ) :
    D.E (fun a => M.E (f a)) = M.E (fun b => D.E fun a => f a b) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm .. 

theorem P_nn (D : Law A) (F : A → Prop) : 0 ≤ D.P F :=
  sum_nonneg fun a _ => mul_nonneg (D.nn _) (by dsimp only; split <;> norm_num)

theorem P_le (D : Law A) (F : A → Prop) : D.P F ≤ 1 := by
  refine le_trans (E_mono (D:=D) (g:=fun _ => 1) ?_) (D.E_const 1).le
  intro a; split <;> norm_num

theorem P_mono {D : Law A} {F G : A → Prop} (h : ∀ a, F a → G a) :
    D.P F ≤ D.P G := by
  apply E_mono
  intro a
  by_cases h₁ : F a
  · simp [h₁,h a h₁]
  · by_cases h₂ : G a <;> simp [h₁,h₂]

theorem P_congr {D : Law A} {F G : A → Prop} (h : ∀ a, F a ↔ G a) :
    D.P F = D.P G := by rw [show F = G from funext (fun a => propext (h a))]

theorem P_true (D : Law A) : D.P (fun _ => True) = 1 := by simp [P,E_const]
theorem P_false (D : Law A) : D.P (fun _ => False) = 0 := by simp [P,E_const]

theorem P_or (D : Law A) (F G : A → Prop) :
    D.P (fun a => F a ∨ G a) ≤ D.P F + D.P G := by
  unfold P
  rw [← E_add]
  apply E_mono
  intro a
  by_cases h : F a <;> by_cases g : G a <;> norm_num [h,g]

theorem P_union {J : Type} (D : Law A) (X : Finset J) (F : J → A → Prop) :
    D.P (fun a => ∃ i ∈ X, F i a) ≤ ∑ i ∈ X, D.P (F i) := by
  induction X using Finset.induction_on with
  | empty => simp [P_false]
  | @insert i X hn ih =>
    rw [sum_insert hn]
    simp only [exists_mem_insert]
    exact (D.P_or _ _).trans (add_le_add le_rfl ih)

theorem P_const (D : Law A) (F : I → A → Prop) {b : ℝ} (h : ∀ i, D.P (F i) ≤ b) :
    D.P (fun a => ∃ i, F i a) ≤ (Fintype.card I:ℝ) * b := by
  have u := D.P_union univ F
  simp only [mem_univ,true_and] at u
  exact u.trans ((sum_le_sum fun i _ => h i).trans (by simp))

theorem P_compl (D : Law A) (F : A → Prop) :
    D.P F + D.P (fun a => ¬ F a) = 1 := by
  unfold P
  rw [← E_add]
  refine Eq.trans (congrArg D.E ?_) (D.E_const 1)
  funext a
  by_cases h : F a <;> simp [h]

theorem P_find (D : Law A) {F : A → Prop} (h : D.P F < 1) : ∃ a, ¬ F a := by
  by_contra! e
  have t : F = fun _ => True := by funext a; simp [e]
  rw [t,P_true] at h
  exact lt_irrefl _ h

def uniform (A : Type) [Fintype A] [Nonempty A] : Law A where
  prob _ := 1 / Fintype.card A
  nn _ := by positivity
  mass := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    have h : (Fintype.card A:ℝ) ≠ 0 := by positivity
    field_simp

theorem P_uniform (A : Type) [Fintype A] [Nonempty A] (F : A → Prop) :
    (uniform A).P F = ((univ.filter F).card:ℝ) / Fintype.card A := by
  unfold P E
  simp only [uniform,mul_ite,mul_one,mul_zero]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]

def prod (D : Law A) (M : Law B) : Law (A × B) where
  prob x := D.prob x.1 * M.prob x.2
  nn x := mul_nonneg (D.nn _) (M.nn _)
  mass := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,M.mass,mul_one,D.mass]

theorem E_prod (D : Law A) (M : Law B) (f : A × B → ℝ) :
    (D.prod M).E f = D.E (fun a => M.E fun b => f (a,b)) := by
  unfold E
  rw [Fintype.sum_prod_type]
  simp only [prod,mul_assoc,mul_sum]

theorem P_prod (D : Law A) (M : Law B) (F : A × B → Prop) :
    (D.prod M).P F = D.E (fun a => M.P fun b => F (a,b)) := E_prod .. 

theorem P_prod_left (D : Law A) (M : Law B) (F : A → Prop) :
    (D.prod M).P (fun a => F a.1) = D.P F := by
  rw [P_prod]
  unfold P
  congr 1
  funext a
  by_cases h : F a <;> simp [h,E_const]

theorem P_prod_right (D : Law A) (M : Law B) (F : B → Prop) :
    (D.prod M).P (fun a => F a.2) = M.P F := by rw [P_prod]; simp only [E_const]

def pi [DecidableEq I] (D : I → Law A) : Law (I → A) where
  prob f := ∏ i, (D i).prob (f i)
  nn f := prod_nonneg fun i _ => (D i).nn (f i)
  mass := by
    rw [← Fintype.prod_sum (fun i a => (D i).prob a)]
    simp [Law.mass]

theorem E_pi [DecidableEq I] (D : I → Law A) (g : I → A → ℝ) :
    (pi D).E (fun f => ∏ i, g i (f i)) = ∏ i, (D i).E (g i) := by
  unfold E
  simp only [pi,← prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem P_pi [DecidableEq I] (D : I → Law A) (G : I → A → Prop) :
    (pi D).P (fun f => ∀ i, G i (f i)) = ∏ i, (D i).P (G i) := by
  unfold P
  rw [← E_pi D (fun i x => if G i x then 1 else 0)]
  congr 1
  funext f
  by_cases h : ∀ i, G i (f i)
  · simp [h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) (p : ι → ℝ)

def coin (hp : Valid p) : Law (Finset ι) where
  prob t := if t ⊆ s then weight s p t else 0
  nn t := by split; exact weight_nn hp _ _; exact le_rfl
  mass := by
    have e : (univ.filter fun t : Finset ι => t ⊆ s) = s.powerset := by ext; simp
    rw [← sum_filter,e]
    simpa [pr,avg] using pr_true s p

theorem E_coin (hp : Valid p) (g : Finset ι → ℝ) : (coin s p hp).E g = avg s p g := by
  have e : (univ.filter fun t : Finset ι => t ⊆ s) = s.powerset := by ext; simp
  simp only [E,coin,ite_mul,zero_mul]
  rw [← sum_filter,e,avg]

theorem P_coin (hp : Valid p) (G : Finset ι → Prop) : (coin s p hp).P G = pr s p G :=
  E_coin ..

def given (F : Finset (Finset ι)) (hp : Valid p) (hs : ∀ b ∈ F, cost s p b ≤ 1/2) :
    Law (Finset ι) where
  prob t := if avoid F t then (coin s p hp).prob t / pr s p (avoid F) else 0
  nn t := by
    split
    · exact div_nonneg ((coin s p hp).nn _) (pr_nn hp _ _)
    · exact le_rfl
  mass := by
    have e := P_coin s p hp (avoid F)
    have v : (∑ t, if avoid F t then (coin s p hp).prob t else 0) = pr s p (avoid F) := by
      simpa only [P,E,mul_ite,mul_one,mul_zero] using e
    rw [← sum_filter,← sum_div]
    rw [← sum_filter] at v
    rw [v,div_self (pr_avoid_pos hp hs).ne']

theorem P_given (F : Finset (Finset ι)) (hp : Valid p) (hs : ∀ b ∈ F, cost s p b ≤ 1/2)
    (G : Finset ι → Prop) : (given s p F hp hs).P G = cond s p F G := by
  rw [cond,← P_coin s p hp]
  unfold P E
  rw [sum_div]
  apply sum_congr rfl
  intro t _
  by_cases h : avoid F t <;> by_cases g : G t <;> simp [given,h,g]

end Law
end
end PL567
end

section
/- Uniform nonzero differences under independent random bijections.
   P. Liu, Erdős 567, Lemma 4.2. -/

namespace PL567.Layer
open Finset
open scoped Classical
noncomputable section

variable {S K : Type} [Fintype S] [Fintype K] [AddGroup K]
  {u v : S} {a b : K}

def choices (u v : S) (a : K) := univ.filter fun f : S ≃ K => f v - f u = a

lemma shift_count (u v : S) (ha : a ≠ 0) (hb : b ≠ 0) :
    (choices u v a).card = (choices u v b).card := by
  let σ (f : S ≃ K) := Equiv.swap (a + f u) (b + f u)
  let g (f : S ≃ K) := f.trans (σ f)
  have fix (f : S ≃ K) : g f u = f u := by
    change σ f (f u) = f u
    apply Equiv.swap_apply_of_ne_of_ne
    · simpa [eq_comm] using ha
    · simpa [eq_comm] using hb
  have inv (f : S ≃ K) : g (g f) = f := by
    ext t
    change σ (g f) (σ f (f t)) = f t
    have e : σ (g f) = σ f := by unfold σ; rw [fix]
    rw [e]
    exact Equiv.swap_apply_self _ _ _
  refine card_bij' (fun f _ => g f) (fun f _ => g f) ?_ ?_ (fun f _ => inv f) (fun f _ => inv f)
  · intro f hf
    have e := sub_eq_iff_eq_add.mp (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [fix,sub_eq_iff_eq_add]
    change σ f (f v) = b + f u
    rw [e]
    exact Equiv.swap_apply_left _ _
  · intro f hf
    have e := sub_eq_iff_eq_add.mp (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [fix,sub_eq_iff_eq_add]
    change σ f (f v) = a + f u
    rw [e]
    exact Equiv.swap_apply_right _ _

lemma counts (hu : u ≠ v) (ha : a ≠ 0) :
    (Fintype.card K - 1) * (choices u v a).card = Fintype.card (S ≃ K) := by
  let E := univ.erase (0:K)
  have he : E.card = Fintype.card K - 1 := by
    unfold E
    rw [card_erase_of_mem (mem_univ _),card_univ]
  calc
    _ = ∑ b ∈ E, ∑ f : S ≃ K, if f v - f u = b then (1:ℕ) else 0 := by
      rw [← he,←smul_eq_mul,←sum_const]
      apply sum_congr rfl
      intro b hb
      rw [sum_boole,Nat.cast_id]
      exact shift_count u v ha (mem_erase.mp hb).1
    _ = ∑ _ : S ≃ K, (1:ℕ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro f _
      have hn : f v - f u ≠ 0 := sub_ne_zero.mpr (f.injective.ne hu.symm)
      simp [E,hn]
    _ = _ := by simp

end
end PL567.Layer
end

section
/- Probability of the difference constraints in P. Liu, Erdős 567, §4.3. -/

namespace PL567
open Finset
open scoped Classical
noncomputable section

namespace Layer
variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]

theorem uniform_pi (G : I → A → Prop) :
    (Law.uniform (I → A)).P (fun f => ∀ i, G i (f i)) =
      ∏ i, (Law.uniform A).P (G i) := by
  rw [←Law.P_pi (fun _ : I => Law.uniform A) G]
  unfold Law.P Law.E
  apply sum_congr rfl
  intro f _
  simp [Law.uniform,Law.pi]

variable {S K : Type} [Fintype S] [Fintype K] [AddGroup K]
  [Nonempty (S ≃ K)] {u v : S} {a : K}

theorem diff (hu : u ≠ v) (ha : a ≠ 0) (hk : 2 ≤ Fintype.card K) :
    (Law.uniform (S ≃ K)).P (fun f => f v - f u = a) =
      1 / ((Fintype.card K:ℝ) - 1) := by
  rw [Law.P_uniform]
  have h := congrArg (Nat.cast : ℕ → ℝ) (counts hu ha)
  rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one] at h
  have hm : (2:ℝ) ≤ Fintype.card K := by exact_mod_cast hk
  have he : (0:ℝ) < Fintype.card (S ≃ K) := by exact_mod_cast Fintype.card_pos
  rw [div_eq_div_iff he.ne' (by linarith : (Fintype.card K:ℝ)-1 ≠ 0),one_mul,mul_comm]
  unfold choices at h
  convert h using 2

theorem diff_le (hu : u ≠ v) (a : K) (hk : 2 ≤ Fintype.card K) :
    (Law.uniform (S ≃ K)).P (fun f => f v - f u = a) ≤ 2 / (Fintype.card K:ℝ) := by
  by_cases h : a = 0
  · subst a
    have hz : (fun f : S ≃ K => f v - f u = 0) = fun _ => False := by
      funext f
      simp [sub_eq_zero,hu.symm]
    rw [hz,Law.P_false]
    positivity
  · have hm : (2:ℝ) ≤ Fintype.card K := by exact_mod_cast hk
    rw [diff hu h hk,div_le_div_iff₀ (by linarith) (by linarith)]
    linarith only [hm]

theorem prescribed (hu : u ≠ v) (δ : Fin 24 → K) (hk : 2 ≤ Fintype.card K) :
    (Law.uniform (Fin 24 → S ≃ K)).P (fun f => ∀ i, f i v - f i u = δ i)
      ≤ (2 / (Fintype.card K:ℝ))^24 := by
  rw [uniform_pi (fun i (e : S ≃ K) => e v - e u = δ i)]
  refine (prod_le_prod₀ (s:=univ) (fun i _ => Law.P_nn _ _) (fun i _ => diff_le hu (δ i) hk)).trans ?_
  simp [div_pow]
end Layer
end
end PL567
end

section
/- Independent formal proof following the geometric setup in Sec. 4.1 of
   Peilin Liu, A superquadratic Ramsey lower bound for the single-edge
   subdivision of K4 (13 Dec 2026). The separated-rank induction below
   avoids the extension field, binary expansion and valuation estimates. -/
namespace PL567.Geo
open Finset
open scoped Classical
variable {K : Type} [Field K] [CharP K 2]

abbrev Cell (K : Type) := Fin 4 → K

def Good (β : K) : Prop := ∀ z : K, z^2 + z ≠ β

def R (β z t : K) := z^2 + z*t + β*t^2

def Q (β : K) (x : Cell K) := x 0 * x 1 + R β (x 2) (x 3)

def Flat (β : K) (S : Finset (Cell K)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Q β (x-y) = 0

theorem good_exists (K : Type) [Field K] [CharP K 2] [Finite K] : ∃ β : K, Good β := by
  by_contra h
  have hs : Function.Surjective (fun z : K => z^2 + z) := by
    intro y
    by_contra hy
    exact h ⟨y, fun z hz => hy ⟨z, hz⟩⟩
  have hi := Finite.injective_iff_surjective.mpr hs
  exact zero_ne_one (hi (a₁ := 0) (a₂ := 1) (by simp [CharTwo.add_self_eq_zero]))

theorem anisotropic {β z t : K} (hg : Good β) (h : R β z t = 0) : z = 0 ∧ t = 0 := by
  by_cases ht : t = 0
  · exact ⟨by simpa [R,ht,sq_eq_zero_iff] using h, ht⟩
  · exfalso
    apply hg (z/t)
    have he := CharTwo.add_eq_zero.mp h
    field_simp
    simpa [mul_add,sq,mul_comm,mul_left_comm,mul_assoc] using he

def P (x y : Cell K) := x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2

theorem R_sub (β z t u v : K) :
    R β (z-u) (t-v) = R β z t + R β u v + z*v + t*u := by
  simp only [R,CharTwo.sub_eq_add,add_sq,CharTwo.two_eq_zero]
  ring

theorem Q_sub (β : K) (x y : Cell K) :
    Q β (x-y) = Q β x + Q β y + P x y := by
  simp only [Q, P, Pi.sub_apply, R, CharTwo.sub_eq_add, add_sq, CharTwo.two_eq_zero]
  ring

omit [CharP K 2] in
theorem Q_smul (β a : K) (x : Cell K) : Q β (a • x) = a^2 * Q β x := by
  simp only [Q, R, Pi.smul_apply, smul_eq_mul]
  ring

theorem Q_symm (β : K) (x y : Cell K) : Q β (x-y) = Q β (y-x) := by
  rw [Q_sub, Q_sub]
  unfold P
  ring

theorem null_last {β : K} (hg : Good β) {v : Cell K} (h : Q β v = 0) (h0 : v 0 = 0) :
    v 2 = 0 ∧ v 3 = 0 := by
  apply anisotropic hg
  simpa only [Q,h0,zero_mul,zero_add] using h

theorem null_dichotomy {β : K} (hg : Good β) {v : Cell K} (h : Q β v = 0)
    (hv : v ≠ 0) : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  by_cases h0 : v 0 = 0
  · right
    intro h1
    obtain ⟨h2,h3⟩ := null_last hg h h0
    apply hv
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · exact .inl h0

/-- Two nonzero null directions with zero polar pairing must be proportional. -/
theorem aligned {β : K} (hg : Good β) {v w : Cell K}
    (hv : v ≠ 0) (h₁ : Q β v = 0) (h₂ : Q β w = 0) (h₃ : Q β (w-v) = 0) :
    ∃ c : K, w = c • v := by
  have hp : P w v = 0 := by simpa only [Q_sub, h₁,h₂, zero_add] using h₃
  by_cases h0 : v 0 = 0
  · obtain ⟨h2,h3⟩ := null_last hg h₁ h0
    have h1 : v 1 ≠ 0 := (null_dichotomy hg h₁ hv).resolve_left (not_not.mpr h0)
    have hw : w 0 = 0 := by
      apply (mul_eq_zero.mp (show w 0 * v 1 = 0 from ?_)).resolve_right h1
      simpa [P,h0,h2,h3] using hp
    obtain ⟨hw2,hw3⟩ := null_last hg h₂ hw
    refine ⟨w 1 / v 1, ?_⟩
    funext i
    fin_cases i <;> simp [h0,h2,h3,hw,hw2,hw3,div_mul_cancel₀ _ h1]
  · let c := w 0 / v 0
    let u := w - c • v
    have hpu : P u v = 0 := by
      calc
        P u v = P w v - 2*c*(v 0*v 1+v 2*v 3) := by
          simp only [P,u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
          ring
        _ = 0 := by simp [hp,CharTwo.two_eq_zero]
    have hu : Q β u = 0 := by
      have h : P w (c • v) = c * P w v := by
        simp only [P, Pi.smul_apply,smul_eq_mul]
        ring
      simp only [u,Q_sub,Q_smul,h,h₁,h₂,hp,mul_zero,zero_add]
    have hu0 : u 0 = 0 := by simp [u,c,div_mul_cancel₀ _ h0]
    obtain ⟨hu2,hu3⟩ := null_last hg hu hu0
    have hu1 : u 1 = 0 := by
      apply (mul_eq_zero.mp (show u 1 * v 0 = 0 from ?_)).resolve_right h0
      simpa [P,hu0,hu2,hu3] using hpu
    refine ⟨c,sub_eq_zero.mp (show u = 0 from ?_)⟩
    funext i
    fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
    · exact hu3

def CoordInj (k : Fin 4) (S : Finset (Cell K)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x k = y k → x = y

theorem coord_inj {β : K} (hg : Good β) {S : Finset (Cell K)} (h : Flat β S) :
    CoordInj 0 S ∨ CoordInj 1 S := by
  by_cases h0 : CoordInj 0 S
  · exact .inl h0
  right
  unfold CoordInj at h0
  push Not at h0
  obtain ⟨x,hx,y,hy,hxy,hne⟩ := h0
  have same (p : Cell K) (hp : p ∈ S) : p 0 = y 0 := by
    have ht : Q β ((p-y)-(x-y)) = 0 := by
      rw [sub_sub_sub_cancel_right]; exact h p hp x hx
    obtain ⟨c,hc⟩ := aligned hg (sub_ne_zero.mpr hne) (h x hx y hy) (h p hp y hy) ht
    have hh := congrFun hc 0
    exact sub_eq_zero.mp (by simpa [hxy] using hh : p 0 - y 0 = 0)
  intro p hp z hz he
  by_contra hn
  rcases null_dichotomy hg (h p hp z hz) (sub_ne_zero.mpr hn) with h1|h1
  · exact h1 (sub_eq_zero.mpr ((same p hp).trans (same z hz).symm))
  · exact h1 (sub_eq_zero.mpr he)

abbrev Dir (K : Type) [Field K] := Kˣ × K

def dir (β : K) (d : Dir K) : Cell K :=
  ![(d.1 : K), R β d.2 1 / (d.1 : K), d.2, 1]

def trace (β : K) (d : Dir K) (p : Cell K) (l : K) : Cell K :=
  p + (l - p 3) • dir β d

omit [CharP K 2] in
theorem card_dir (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    Fintype.card (Dir K) = Fintype.card K * (Fintype.card K - 1) := by
  rw [Fintype.card_prod,Fintype.card_units,mul_comm]

omit [CharP K 2] in
@[simp] theorem dir_last (β : K) (d : Dir K) : dir β d 3 = (1 : K) := rfl

theorem dir_null (β : K) (d : Dir K) : Q β (dir β d) = 0 := by
  change ((d.1 : K) * (R β d.2 1 / (d.1 : K)) + R β d.2 1) = 0
  rw [mul_div_cancel₀ _ d.1.ne_zero,CharTwo.add_self_eq_zero]

omit [CharP K 2] in
@[simp] theorem trace_last (β : K) (d : Dir K) (p : Cell K) (l : K) :
    trace β d p l 3 = l := by simp [trace]

omit [CharP K 2] in
@[simp] theorem trace_self (β : K) (d : Dir K) (p : Cell K) :
    trace β d p (p 3) = p := by simp [trace]

omit [CharP K 2] in
theorem trace_diff (β : K) (d : Dir K) (p : Cell K) (l : K) :
    trace β d p l - p = (l - p 3) • dir β d := by simp [trace]

omit [CharP K 2] in
theorem trace_trace (β : K) (d : Dir K) (p : Cell K) (l m : K) :
    trace β d (trace β d p l) m = trace β d p m := by
  rw [trace,trace_last,trace,trace,add_assoc,←add_smul]
  congr 2
  ring

theorem trace_null (β : K) (d : Dir K) (p : Cell K) (l m : K) :
    Q β (trace β d p l - trace β d p m) = 0 := by
  rw [← trace_trace β d p m l,trace_diff,Q_smul,dir_null,mul_zero]

omit [CharP K 2] in
theorem trace_inj {β : K} {p : Cell K} {l : K} (h : l ≠ p 3) :
    Function.Injective (fun d => trace β d p l) := by
  intro d e he
  have hd : dir β d = dir β e := by
    exact (smul_right_injective (Cell K) (sub_ne_zero.mpr h)) (add_left_cancel he)
  exact Prod.ext (Units.ext (congrFun hd 0)) (congrFun hd 2)

theorem unique_trace {β : K} (hg : Good β) {p q : Cell K} (h : Q β (q - p) = 0)
    (hne : q 3 ≠ p 3) : ∃! d : Dir K, q = trace β d p (q 3) := by
  let a := q 3 - p 3
  let v := a⁻¹ • (q-p)
  have ha : a ≠ 0 := sub_ne_zero.mpr hne
  have hv : Q β v = 0 := by rw [Q_smul,h,mul_zero]
  have h3 : v 3 = 1 := inv_mul_cancel₀ ha
  have h0 : v 0 ≠ 0 := fun he => one_ne_zero (h3.symm.trans (null_last hg hv he).2)
  let d : Dir K := (Units.mk0 (v 0) h0,v 2)
  have h1 : v 1 = R β (v 2) 1 / v 0 := by
    apply (eq_div_iff h0).mpr
    rw [mul_comm,←h3]
    exact CharTwo.add_eq_zero.mp hv
  have hd : v = dir β d := by
    funext i
    fin_cases i
    · rfl
    · exact h1
    · rfl
    · exact h3
  have he : q = trace β d p (q 3) := by
    rw [trace,←hd]
    change q = p + a • (a⁻¹ • (q-p))
    rw [smul_inv_smul₀ ha, add_sub_cancel]
  exact ⟨d,he,fun e he' => trace_inj hne (he'.symm.trans he)⟩

theorem common_trace {β : K} (hg : Good β) {p r : Cell K} {d : Dir K} {l : K}
    (hne : l ≠ p 3) (h : Q β (r - p) = 0) (hr : Q β (r - trace β d p l) = 0) :
    r = trace β d p (r 3) := by
  have hv : trace β d p l ≠ p := fun he => hne ((trace_last β d p l).symm.trans (congrFun he 3))
  have h₁ : Q β (trace β d p l - p) = 0 := by rw [trace_diff,Q_smul,dir_null,mul_zero]
  have h₃ : Q β ((r-p) - (trace β d p l - p)) = 0 := by
    rw [sub_sub_sub_cancel_right]; exact hr
  obtain ⟨c,hc⟩ := aligned hg (sub_ne_zero.mpr hv) h₁ h h₃
  rw [trace_diff, smul_smul] at hc
  have h3 : r 3 - p 3 = c * (l - p 3) := by simpa using congrFun hc 3
  rw [trace, h3, ← hc, add_sub_cancel]

end PL567.Geo
end

section
/- Absolute and relative coordinates for the affine lift of P. Liu, §4. -/
namespace PL567.Lift
open Finset
open scoped Classical
noncomputable section

abbrev Space (K : Type) := Fin 3 → K
abbrev Addr (K : Type) := Fin 24 → Space K
abbrev Line (K : Type) [Field K] := Geo.Dir K × Space K
abbrev Path (K : Type) [Field K] := Fin 24 → Line K
abbrev Draw (S K : Type) [Field K] :=
  (Fin 24 → S ≃ K) × ((S → Addr K) × Finset (Fin 24 × Line K))

variable {K S : Type} [Field K]

def pack (s : Space K) (t : K) : Geo.Cell K := ![s 0,s 1,s 2,t]
def xyz (p : Geo.Cell K) : Space K := ![p 0,p 1,p 2]
def ray (β : K) (l : Line K) (t : K) : Geo.Cell K :=
  Geo.trace β l.1 (pack l.2 0) t
def foot (β : K) (d : Geo.Dir K) (p : Geo.Cell K) : Space K :=
  xyz (Geo.trace β d p 0)
def σ (β : K) (layer : Fin 24 → S ≃ K) (tag : Path K) (a : S) : Addr K :=
  fun i => xyz (ray β (tag i) (layer i a))
def pointAt (β : K) (ω : Draw S K) (tag : Path K) (a : S) : Addr K :=
  σ β ω.1 tag a - ω.2.1 a
def active (ω : Draw S K) (tag : Path K) : Prop :=
  ∀ i, (i,tag i) ∈ ω.2.2
def cell (ω : Draw S K) (a : S) (u : Addr K) (i : Fin 24) : Geo.Cell K :=
  pack (u i + ω.2.1 a i) (ω.1 i a)
def rel (ω : Draw S K) (z a : S) (u : Addr K) (i : Fin 24) : Geo.Cell K :=
  cell ω a u i - cell ω z 0 i
def absLine (β : K) (ω : Draw S K) (z : S) (i : Fin 24) (l : Line K) : Line K :=
  (l.1,foot β l.1 (pack l.2 0 + cell ω z 0 i))
def act (β : K) (ω : Draw S K) (z a : S) (u : Addr K) (i : Fin 24) (d : Geo.Dir K) : Prop :=
  (i,absLine β ω z i (d,foot β d (rel ω z a u i))) ∈ ω.2.2
def pathThrough (β : K) (layer : Fin 24 → S ≃ K) (z : S) (x t : Addr K)
    (ρ : Fin 24 → Geo.Dir K) : Path K :=
  fun i => (ρ i,foot β (ρ i) (pack (x i + t i) (layer i z)))

omit [Field K] in
@[simp] theorem pack_last (s : Space K) (t : K) : pack s t 3 = t := rfl
omit [Field K] in
@[simp] theorem xyz_pack (s : Space K) (t : K) : xyz (pack s t) = s := by
  funext i
  fin_cases i <;> rfl
omit [Field K] in
theorem pack_xyz (p : Geo.Cell K) : pack (xyz p) (p 3) = p := by
  funext i
  fin_cases i <;> rfl
omit [Field K] in
theorem pack_xyz_of {p : Geo.Cell K} {t : K} (h : p 3 = t) : pack (xyz p) t = p :=
  h ▸ pack_xyz p
@[simp] theorem ray_last (β : K) (l : Line K) (t : K) : ray β l t 3 = t :=
  Geo.trace_last _ _ _ _
@[simp] theorem cell_last (ω : Draw S K) (a : S) (u : Addr K) (i : Fin 24) :
    cell ω a u i 3 = ω.1 i a := rfl
@[simp] theorem rel_last (ω : Draw S K) (z a : S) (u : Addr K) (i : Fin 24) :
    rel ω z a u i 3 = ω.1 i a - ω.1 i z := rfl

theorem trace_add (β : K) (d : Geo.Dir K) (p r : Geo.Cell K) (l : K) :
    Geo.trace β d (p+r) (l+r 3) = Geo.trace β d p l + r := by
  simp only [Geo.trace, Pi.add_apply,add_sub_add_right_eq_sub]
  exact add_right_comm _ _ _

theorem trace_translate (β : K) (d : Geo.Dir K) (p r : Geo.Cell K) (l : K) :
    Geo.trace β d (p+r) l = Geo.trace β d p (l-r 3) + r := by
  simpa only [sub_add_cancel] using trace_add β d p r (l-r 3)

theorem foot_pack (β : K) (d : Geo.Dir K) (p : Geo.Cell K) :
    pack (foot β d p) 0 = Geo.trace β d p 0 :=
  pack_xyz_of (Geo.trace_last _ _ _ _)

theorem foot_translate (β : K) (d : Geo.Dir K) (p r : Geo.Cell K) :
    foot β d (Geo.trace β d p 0 + r) = foot β d (p+r) := by
  rw [foot,foot,trace_translate,Geo.trace_trace,trace_translate]

theorem foot_inj (β : K) (d : Geo.Dir K) {p r : Geo.Cell K}
    (h : p 3 = r 3) (hf : foot β d p = foot β d r) : p = r := by
  have he := congrArg (fun s => Geo.trace β d (pack s 0) (p 3)) hf
  rw [foot_pack,foot_pack,Geo.trace_trace,Geo.trace_trace,Geo.trace_self,h,Geo.trace_self] at he
  exact he

theorem absLine_inj (β : K) (ω : Draw S K) (z : S) (i : Fin 24) :
    Function.Injective (absLine β ω z i) := by
  rintro ⟨d,s⟩ ⟨f,t⟩ he
  have hd : d = f := congrArg Prod.fst he
  subst f
  have hft : foot β d (pack s 0 + cell ω z 0 i) = foot β d (pack t 0 + cell ω z 0 i) :=
    congrArg Prod.snd he
  have hs := add_right_cancel (foot_inj β d (p := pack s 0 + cell ω z 0 i) (r := pack t 0 + cell ω z 0 i) rfl hft)
  exact Prod.ext rfl (by simpa using congrArg xyz hs)

theorem absLine_foot (β : K) (ω : Draw S K) (z a : S) (u : Addr K) (i : Fin 24) (d : Geo.Dir K) :
    absLine β ω z i (d,foot β d (rel ω z a u i)) = (d,foot β d (cell ω a u i)) := by
  change (_,foot _ _ (pack (foot _ _ _) 0 + cell ω z 0 i)) = _
  rw [foot_pack,foot_translate,rel,sub_add_cancel]

theorem ray_foot (β : K) (d : Geo.Dir K) (p : Geo.Cell K) (t : K) :
    ray β (d,foot β d p) t = Geo.trace β d p t := by
  change Geo.trace β d (pack (foot β d p) 0) _ = _
  rw [foot_pack,Geo.trace_trace]

theorem foot_ray (β : K) (l : Line K) (t : K) : foot β l.1 (ray β l t) = l.2 := by
  rw [foot,ray,Geo.trace_trace]
  change xyz (Geo.trace β l.1 (pack l.2 0) (pack l.2 0 3)) = _
  rw [Geo.trace_self,xyz_pack]

theorem cell_pointAt (β : K) (ω : Draw S K) (tag : Path K) (a : S) (i : Fin 24) :
    cell ω a (pointAt β ω tag a) i = ray β (tag i) (ω.1 i a) := by
  rw [cell,pointAt,Pi.sub_apply,sub_add_cancel]
  exact pack_xyz_of (ray_last _ _ _)

theorem cell_inj (ω : Draw S K) (a : S) {u v : Addr K}
    (h : ∀ i, cell ω a u i = cell ω a v i) : u = v := by
  funext i
  have hh := congrArg xyz (h i)
  simpa only [cell, xyz_pack, add_left_inj] using hh

@[simp] theorem pathThrough_point (β : K) (ω : Draw S K) (z : S) (x : Addr K)
    (ρ : Fin 24 → Geo.Dir K) :
    pointAt β ω (pathThrough β ω.1 z x (ω.2.1 z) ρ) z = x := by
  apply cell_inj ω z
  intro i
  rw [cell_pointAt,pathThrough,ray_foot]
  exact Geo.trace_self β (ρ i) (cell ω z x i)

theorem pathThrough_inj (β : K) (layer : Fin 24 → S ≃ K) {z a : S} (hne : a ≠ z)
    (x t : Addr K) :
    Function.Injective (fun ρ => σ β layer (pathThrough β layer z x t ρ) a) := by
  intro ρ ρ' he
  funext i
  have hh := congrFun he i
  let p := pack (x i + t i) (layer i z)
  have ht : layer i a ≠ p 3 := (layer i).injective.ne hne
  apply Geo.trace_inj (β := β) ht
  have h₁ := pack_xyz_of (Geo.trace_last β (ρ i) p (layer i a))
  have h₂ := pack_xyz_of (Geo.trace_last β (ρ' i) p (layer i a))
  dsimp only
  rw [←h₁,←h₂]
  apply congrArg (fun r => pack r (layer i a))
  simpa only [σ,pathThrough,ray_foot] using hh

def absPath (β : K) (ω : Draw S K) (z : S) (l : Path K) : Path K :=
  fun i => absLine β ω z i (l i)

def lineOn (β : K) (ω : Draw S K) (z : S) (l : Path K) : Prop :=
  active ω (absPath β ω z l)

def countCells [Fintype S] (β : K) (G : SimpleGraph S) (ω : Draw S K) (z : S)
    (p : Fin 24 → Geo.Cell K) (P : Fin 24 → Finset (Geo.Dir K)) : ℕ :=
  (univ.filter fun a => G.Adj z a ∧ (∀ i, p i 3 = ω.1 i a - ω.1 i z) ∧
    ∀ i, ∀ d ∈ P i, (i,absLine β ω z i (d,foot β d (p i))) ∈ ω.2.2).card

end
end PL567.Lift
end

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
/- P. Liu, Erdős 567, §6.2. Free coordinates after a two-point pinning.
   Resampling one free coordinate preserves the pinned event. -/
namespace PL567.Layer
open Finset
open scoped Classical
noncomputable section

variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    {a b c d : S} {x y : A} {δ : ℝ}

def pin (a b : S) (x y : A) (f : S → A) := f a = x ∧ f b = y

lemma pin_prob (hab : a ≠ b) (x y : A) :
    (Law.uniform (S → A)).P (pin a b x y) = (1 / (Fintype.card A:ℝ))^2 := by
  let L (i : S) (z : A) := (i = a → z = x) ∧ (i = b → z = y)
  have eq : pin a b x y = (fun f => ∀ i, L i (f i)) := by
    funext f
    apply propext
    exact ⟨fun h i => ⟨fun e => e.symm ▸ h.1, fun e => e.symm ▸ h.2⟩,
      fun h => ⟨(h a).1 rfl,(h b).2 rfl⟩⟩
  rw [eq,uniform_pi L,←prod_subset (subset_univ ({a,b}:Finset S))]
  · rw [prod_insert (by simp [hab]),prod_singleton,Law.P_uniform,Law.P_uniform]
    have h₁ : @Finset.filter A (L a) (fun i => Classical.propDecidable _) univ = {x} := by ext; simp [L,hab]
    have h₂ : @Finset.filter A (L b) (fun i => Classical.propDecidable _) univ = {y} := by ext; simp [L,hab.symm]
    rw [h₁,h₂,card_singleton,card_singleton,Nat.cast_one,pow_two]
  · intro i _ hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    rw [show L i = fun _ => True by funext z; simp [L,hi.1,hi.2],Law.P_true]

lemma refresh (d : S) (F : (S → A) → Prop) :
    (Law.uniform (S → A)).P F =
    (Law.uniform (S → A)).E (fun f => (Law.uniform A).P
      (fun t => F (Function.update f d t))) := by
  let D := Law.uniform (S → A)
  let M := Law.uniform A
  let r : ((S → A) × A) → ((S → A) × A) := fun w => (Function.update w.1 d w.2,w.1 d)
  have hr : Function.Involutive r := by
    rintro ⟨f,t⟩
    simp [r]
  rw [←Law.P_prod_left D M F]
  have heq : (D.prod M).P (fun w => F w.1) = (D.prod M).P (fun w => F (r w).1) := by
    unfold Law.P Law.E
    symm
    refine Fintype.sum_equiv (Equiv.ofBijective r hr.bijective) _ _ ?_
    intro w
    rfl
  rw [heq,Law.P_prod]

def thin (O : S → A → S → A → Prop) (δ : ℝ) : Prop :=
  ∀ c x d, (Law.uniform A).P (O c x d) ≤ δ

variable {O : S → A → S → A → Prop}

lemma fresh_free (ht : thin O δ) (hcd : c ≠ d) (ha : a ≠ d) (hb : b ≠ d) :
    (Law.uniform (S → A)).P (fun f => pin a b x y f ∧ O c (f c) d (f d)) ≤
      δ * (Law.uniform (S → A)).P (pin a b x y) := by
  rw [refresh d,Law.P,←Law.E_scale]
  refine Law.E_mono fun f => ?_
  by_cases h : pin a b x y f
  · simp only [ite_eq_left h,mul_one]
    exact le_trans (Law.P_mono (fun t hh => by
      simpa [Function.update_of_ne hcd] using hh.2)) (ht c (f c) d)
  · rw [ite_eq_right h,mul_zero]
    refine le_trans (Law.P_mono (G:=fun _ => False) ?_) (Law.P_false _).le
    intro t ht
    exact h (by simpa [pin,Function.update_of_ne ha,Function.update_of_ne hb] using ht.1)

def unobstructed (O : S → A → S → A → Prop) (f : S → A) : Prop :=
  ∀ c d, c ≠ d → ¬ O c (f c) d (f d)

def sym (O : S → A → S → A → Prop) : Prop :=
  ∀ ⦃c r d t⦄, O c r d t → O d t c r

lemma bad_pair (ht : thin O δ) (hs : sym O) (hδ : 0 ≤ δ) (hxy : ¬O a x b y)
    (c d : S) :
    (Law.uniform (S → A)).P (fun f => pin a b x y f ∧ c ≠ d ∧ O c (f c) d (f d)) ≤
      δ * (Law.uniform (S → A)).P (pin a b x y) := by
  by_cases hd : a ≠ d ∧ b ≠ d
  · by_cases ne : c ≠ d
    · exact le_trans (Law.P_mono (fun _ h => ⟨h.1,h.2.2⟩)) (fresh_free ht ne hd.1 hd.2)
    · exact le_trans (Law.P_mono (G:=fun _ => False) (fun _ h => ne h.2.1))
        ((Law.P_false _).le.trans (mul_nonneg hδ (Law.P_nn _ _)))
  by_cases hc : a ≠ c ∧ b ≠ c
  · by_cases ne : d ≠ c
    · exact le_trans (Law.P_mono (fun _ h => ⟨h.1,hs h.2.2⟩)) (fresh_free ht ne hc.1 hc.2)
    · exact le_trans (Law.P_mono (G:=fun _ => False) (fun _ h => ne h.2.1.symm))
        ((Law.P_false _).le.trans (mul_nonneg hδ (Law.P_nn _ _)))
  refine le_trans (Law.P_mono (G:=fun _ => False) ?_)
    ((Law.P_false _).le.trans (mul_nonneg hδ (Law.P_nn _ _)))
  rintro f ⟨⟨hx,hy⟩,hne,h⟩
  apply hxy
  rw [←hx,←hy]
  rw [not_and_or,not_ne_iff,not_ne_iff] at hc hd
  rcases hc with rfl|rfl <;> rcases hd with rfl|rfl
  · exact (hne rfl).elim
  · exact h
  · exact hs h
  · exact (hne rfl).elim

theorem pinned (ht : thin O δ) (hs : sym O) (hδ : 0 ≤ δ) (hxy : ¬O a x b y)
    (hab : a ≠ b) (hc : (Fintype.card S:ℝ)^2 * δ ≤ 1/2) :
    (1 / (Fintype.card A:ℝ))^2 / 2 ≤
      (Law.uniform (S → A)).P (fun f => pin a b x y f ∧ unobstructed O f) := by
  let M := Law.uniform (S → A)
  let F := fun p : S × S => fun f => pin a b x y f ∧ p.1 ≠ p.2 ∧ O p.1 (f p.1) p.2 (f p.2)
  have hu := M.P_const F (fun p => bad_pair ht hs hδ hxy p.1 p.2)
  rw [Fintype.card_prod,Nat.cast_mul,←pow_two,←mul_assoc] at hu
  have hc' := hu.trans (mul_le_mul_of_nonneg_right hc (Law.P_nn _ _))
  have h : M.P (pin a b x y) ≤ M.P (fun f => pin a b x y f ∧ unobstructed O f) +
      M.P (fun f => ∃ p, F p f) := by
    refine le_trans (Law.P_mono ?_) (M.P_or _ _)
    intro f hf
    by_cases hs' : unobstructed O f
    · exact Or.inl ⟨hf,hs'⟩
    · unfold unobstructed at hs'
      push Not at hs'
      obtain ⟨c,d,hcd,ho⟩ := hs'
      exact Or.inr ⟨(c,d),hf,hcd,ho⟩
  change _ ≤ M.P _
  rw [←pin_prob hab x y]
  change M.P (pin a b x y) / 2 ≤ M.P _
  linarith only [h,hc']

end
end PL567.Layer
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
/- A common language for the lift and blocking arguments, P. Liu §§4–6. -/
namespace PL567
open SimpleGraph Finset
open scoped Classical

structure Frame (U V : Type) where
  label : U → V
  P : SimpleGraph V
  L : SimpleGraph V
  J : SimpleGraph U
  sub : L ≤ P
  edge : ∀ ⦃x y⦄, J.Adj x y → L.Adj (label x) (label y)
  page : ∀ ⦃x y⦄, D J x y → P.Adj (label x) (label y) ∧ L.Adj (label x) (label y)

namespace Frame
variable {U V : Type} (p : Frame U V)

def F (z : V) (x : U) : Prop := p.P.Adj z (p.label x)
def Nbr (z : V) (x : U) : Prop := p.L.Adj z (p.label x)
def Apart (x y : U) : Prop := p.label x ≠ p.label y ∧ ¬ p.P.Adj (p.label x) (p.label y)
def Link (x y : U) : Prop := p.J.Adj x y ∨ D p.J x y

def Candidate (x y : U) : Prop :=
  p.Apart x y ∧ (∃ z, p.Nbr z x ∧ p.Nbr z y) ∧ ¬ EE p.J x y ∧ ¬ ED p.J x y ∧ ¬ ED p.J y x ∧ ¬ DD p.J x y

def Through (z : V) (x y : U) : Prop :=
  ∃ w, p.label w = z ∧ p.Link x w ∧ p.Link y w

def Path (B : SimpleGraph U) (x y w : U) : Prop :=
  (p.Link x w ∧ B.Adj y w) ∨ (p.Link y w ∧ B.Adj x w) ∨ (B.Adj x w ∧ B.Adj y w)

def Blocked (B : SimpleGraph U) (x y : U) : Prop :=
  ¬ p.Apart x y ∨ (∃ z, (p.Nbr z x ∧ p.F z y) ∨ (p.Nbr z y ∧ p.F z x)) ∨
    ∃ w, p.Path B x y w

structure Profile [Fintype U] [Fintype V] (q : ℕ) : Prop where
  fiber : ∀ z, (univ.filter fun x => p.label x = z).card = Scale.M q
  degree : ∀ z, ((univ.filter (p.P.Adj z)).card : ℝ) ≤ Scale.D0 q
  common : ∀ ⦃x y⦄, x ≠ y → (univ.filter fun z => p.P.Adj x z ∧ p.P.Adj y z).card ≤ q^2
  transfer : ∀ ⦃x y⦄, x ≠ y → ¬ p.P.Adj x y →
    ((univ.filter fun z => p.P.Adj x z ∧ EE p.P z y).card : ℝ) ≤ Scale.d q / (q:ℝ)^17
  per : ∀ x z, (univ.filter fun w => p.label w = z ∧ p.Link x w).card ≤ 2 * Scale.b q ^ 2

variable {p} {x y z : U} {w : V} {B : SimpleGraph U}

theorem Nbr.f (h : p.Nbr w x) : p.F w x := p.sub h

theorem Link.f (h : p.Link x y) : p.F (p.label y) x :=
  h.elim (fun e => p.sub (p.edge e.symm)) (fun d => (p.page d.symm).1)

theorem Apart.symm (h : p.Apart x y) : p.Apart y x := ⟨h.1.symm,fun e => h.2 e.symm⟩

theorem Link.symm (h : p.Link x y) : p.Link y x := h.imp Adj.symm D.symm

theorem Candidate.symm (h : p.Candidate x y) : p.Candidate y x := by
  obtain ⟨a,⟨z,hx,hy⟩,ee,ed,de,dd⟩ := h
  refine ⟨a.symm,⟨z,hy,hx⟩,?_,de,ed,?_⟩
  · rintro ⟨w,wy,wx⟩; exact ee ⟨w,wx,wy⟩
  · rintro ⟨w,wy,wx⟩; exact dd ⟨w,wx,wy⟩

theorem Path.symm (h : p.Path B x y z) : p.Path B y x z := by
  rcases h with h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h.symm)

theorem Blocked.symm (h : p.Blocked B x y) : p.Blocked B y x := by
  rcases h with h|⟨w,hw⟩|⟨w,hw⟩
  · exact .inl (fun e => h e.symm)
  · exact .inr (.inl ⟨w,hw.symm⟩)
  · exact .inr (.inr ⟨w,hw.symm⟩)

theorem blocks (u : Supplement p.J B) : Blocks (p.J ⊔ B) (p.Blocked B) := by
  constructor
  · rintro x y _ ⟨z,hx,hy⟩
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact .inr (.inl ⟨p.label z,.inl ⟨p.edge hx.symm,p.sub (p.edge hy.symm)⟩⟩)
    · exact .inr (.inr ⟨z,.inl ⟨.inl hx,hy⟩⟩)
    · exact .inr (.inr ⟨z,.inr (.inl ⟨.inl hy,hx⟩)⟩)
    · exact .inr (.inr ⟨z,.inr (.inr ⟨hx,hy⟩)⟩)
  · rintro x y _ ⟨z,hx,hy⟩
    have d := u.eqD.mp hy
    rcases hx with hx|hx
    · exact .inr (.inl ⟨p.label z,.inl ⟨p.edge hx.symm,(p.page d.symm).1⟩⟩)
    · exact .inr (.inr ⟨z,.inr (.inl ⟨.inr d,hx⟩)⟩)
  · rintro x y _ ⟨z,hx,hy⟩
    exact .inr (.inl ⟨p.label z,.inl ⟨(p.page (u.eqD.mp hx).symm).2,(p.page (u.eqD.mp hy).symm).1⟩⟩)

end Frame
end PL567
end

section
namespace PL567.Lift
open Finset
open scoped Classical
noncomputable section
variable {K S I V : Type} [Field K]
variable {β : K} {ω : Draw S K} {l g k : Path K} {a b c : S} {u : Addr K}

theorem pathThrough_eq (ha : pointAt β ω l a = u) :
    pathThrough β ω.1 a u (ω.2.1 a) (fun i => (l i).1) = l := by
  subst u
  funext i
  refine Prod.ext rfl ?_
  change foot β (l i).1 (cell ω a (pointAt β ω l a) i) = (l i).2
  rw [cell_pointAt,foot_ray]

theorem path_unique (hab : a ≠ b) (ha : pointAt β ω l a = pointAt β ω g a)
    (hb : pointAt β ω l b = pointAt β ω g b) : l = g := by
  have hdir : (fun i => (l i).1) = (fun i => (g i).1) := by
    apply pathThrough_inj β ω.1 hab.symm (pointAt β ω g a) (ω.2.1 a)
    dsimp only
    rw [pathThrough_eq ha, pathThrough_eq (l := g) rfl]
    exact sub_left_inj.mp hb
  exact (pathThrough_eq ha).symm.trans ((congrArg _ hdir).trans
    (pathThrough_eq (β := β) (ω := ω) (a := a) (l := g) rfl))

theorem same_ray (β : K) (l : Line K) (s t : K) :
    Geo.trace β l.1 (ray β l s) t = ray β l t := Geo.trace_trace _ _ _ _ _

variable [CharP K 2]
theorem triangle (hg : Geo.Good β) (hab : a ≠ b) (hbc : b ≠ c)
    (ha : pointAt β ω l a = pointAt β ω k a)
    (hb : pointAt β ω l b = pointAt β ω g b)
    (hc : pointAt β ω g c = pointAt β ω k c) : l = g := by
  apply path_unique hbc hb
  apply cell_inj ω c
  intro i
  have h₁ := congrArg (fun x => cell ω a x i) ha
  have h₂ := congrArg (fun x => cell ω b x i) hb
  have h₃ := congrArg (fun x => cell ω c x i) hc
  simp only [cell_pointAt] at h₁ h₂ h₃ ⊢
  have hp : ω.1 i b ≠ ray β (l i) (ω.1 i a) 3 := by
    rw [ray_last]; exact (ω.1 i).injective.ne hab.symm
  have hx : Geo.Q β (ray β (g i) (ω.1 i c) - ray β (l i) (ω.1 i a)) = 0 := by
    rw [h₁,h₃]
    exact Geo.trace_null _ _ _ _ _
  have hy : Geo.Q β (ray β (g i) (ω.1 i c) -
      Geo.trace β (l i).1 (ray β (l i) (ω.1 i a)) (ω.1 i b)) = 0 := by
    rw [same_ray,h₂]
    exact Geo.trace_null _ _ _ _ _
  have h₄ := Geo.common_trace hg hp hx hy
  rw [ray_last,same_ray] at h₄
  exact h₄.symm

def atlas (β : K) (A : I → S ↪ V) (η : I → Draw S K) (i : I × Path K) :
    S ↪ (V × Addr K) where
  toFun s := (A i.1 s,pointAt β (η i.1) i.2 s)
  inj' _ _ h := (A i.1).injective (congrArg Prod.fst h)

def allowed (η : I → Draw S K) (i : I × Path K) := active (η i.1) i.2

variable {A : I → S ↪ V} {η : I → Draw S K} {G : SimpleGraph S}

omit [CharP K 2] in
theorem project (β : K) (A : I → S ↪ V) (η : I → Draw S K) :
    Project (atlas β A η) A Prod.fst Prod.fst := ⟨fun _ _ => rfl⟩

omit [CharP K 2] in
theorem atlas_eq {i : I}
    (h : atlas β A η (i,l) a = atlas β A η (i,g) b) :
    a = b ∧ pointAt β (η i) l a = pointAt β (η i) g b :=
  ⟨(A i).injective (congrArg Prod.fst h),congrArg Prod.snd h⟩

theorem clean (hg : Geo.Good β) (hA : Clean A) (η : I → Draw S K) :
    Clean (atlas β A η) := by
  apply (project β A η).clean hA
  · rintro ⟨i,l⟩ ⟨j,g⟩ x y hij hxy ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨a',ha⟩ ⟨b',hb⟩
    change i = j at hij
    subst j
    obtain ⟨rfl,ha'⟩ := atlas_eq ha
    obtain ⟨rfl,hb'⟩ := atlas_eq hb
    exact Prod.ext rfl (path_unique (fun h => hxy (congrArg _ h)) ha'.symm hb'.symm)
  · rintro ⟨i,l⟩ ⟨j,g⟩ ⟨k',k⟩ x y z hij hjk hxy hyz _ ⟨a,rfl⟩ ⟨b,rfl⟩
      ⟨b',hb⟩ ⟨c,rfl⟩ ⟨c',hc⟩ ⟨a',ha⟩
    change i = j at hij
    change j = k' at hjk
    subst j k'
    have hab : a ≠ b := fun he => hxy (congrArg _ he)
    have hbc : b' ≠ c := fun he => hyz (hb.symm.trans (congrArg _ he))
    obtain ⟨rfl,ha'⟩ := atlas_eq ha
    obtain ⟨rfl,hb'⟩ := atlas_eq hb
    obtain ⟨rfl,hc'⟩ := atlas_eq hc
    exact .inl (Prod.ext rfl (triangle hg hab hbc ha'.symm hb'.symm hc'.symm))

omit [CharP K 2] [Field K] in
theorem copyLink {P : I → Prop} (hA : Clean A) {x y : V}
    (h : (Copies A G P).Adj x y ∨ D (Copies A G P) x y) :
    (Copies A (aug G) P).Adj x y := by
  rcases h with h|d
  · obtain ⟨i,hp,u,v,hg,hu,hv⟩ := h
    exact ⟨i,hp,u,v,Or.inl hg,hu,hv⟩
  · exact hA.diamond d

def frame (β : K) (A : I → S ↪ V) (G : SimpleGraph S) (η : I → Draw S K)
    (hg : Geo.Good β) (hA : Clean A) (hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v) :
    Frame (V × Addr K) V where
  label := Prod.fst
  P := Shadow A
  L := Copies A (aug G) (fun _ => True)
  J := Copies (atlas β A η) G (allowed η)
  sub := Copies.shadow
  edge _ _ e := copyLink hA (.inl ((project β A η).edge e))
  page _ _ e := by
    have h := (project β A η).page (clean hg hA η) e
    exact ⟨hA.pages_in_shadow h,copyLink hA (.inr h)⟩

variable {hg : Geo.Good β} {hA : Clean A} {hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v}
variable {x y : V × Addr K}

theorem link_shadow (e : (frame β A G η hg hA hs).Link x y) :
    (Shadow (atlas β A η)).Adj x y := by
  rcases e with e|e
  · exact Copies.shadow e
  · exact (clean hg hA η).pages_in_shadow e

omit [CharP K 2] in
theorem shadow_ne {x y : V × Addr K} (e : (Shadow (atlas β A η)).Adj x y) :
    x.1 ≠ y.1 := (project β A η).edge e |>.ne

omit [CharP K 2] in
theorem shadow_same (hh : Clean A) (e : (Shadow (atlas β A η)).Adj x y)
    {i : I} (ha : A i a = x.1) (hb : A i b = y.1) :
    ∃ l : Path K, pointAt β (η i) l a = x.2 ∧ pointAt β (η i) l b = y.2 := by
  have hne := shadow_ne e
  obtain ⟨⟨j,l⟩,_,a',b',_,ea,eb⟩ := e
  have he : A j a' = x.1 := congrArg Prod.fst ea
  have hf : A j b' = y.1 := congrArg Prod.fst eb
  have hij := hh.single hne (i := i) (j := j) ⟨a,ha⟩ ⟨b,hb⟩ ⟨a',he⟩ ⟨b',hf⟩
  subst j
  have ha' := (A i).injective (he.trans ha.symm)
  have hb' := (A i).injective (hf.trans hb.symm)
  subst a' b'
  exact ⟨l,congrArg Prod.snd ea,congrArg Prod.snd eb⟩

variable [Fintype K] [Fintype V]

omit [Fintype V] [CharP K 2] [Field K] in
theorem card_addr {q : ℕ} (hc : Fintype.card K = q) : Fintype.card (Addr K) = Scale.M q := by
  simp only [Addr,Space,Fintype.card_fun,Fintype.card_fin,hc,Scale.M,Scale.b,←pow_mul]

omit [CharP K 2] in
theorem fiber {q : ℕ} (hc : Fintype.card K = q) (z : V) :
    (univ.filter fun x : V × Addr K => x.1 = z).card = Scale.M q := by
  have he : (univ.filter fun x : V × Addr K => x.1 = z) =
      (univ : Finset (Addr K)).image (fun x => (z,x)) := by
    ext x
    obtain ⟨v,u⟩ := x
    simp [eq_comm]
  rw [he,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),card_univ,card_addr hc]

theorem per {q : ℕ} (hc : Fintype.card K = q) (x : V × Addr K) (z : V) :
    (univ.filter fun w => w.1 = z ∧ (frame β A G η hg hA hs).Link x w).card ≤
      2 * Scale.b q ^ 2 := by
  let Y := univ.filter fun w => w.1 = z ∧ (frame β A G η hg hA hs).Link x w
  by_cases hy : Y.Nonempty
  · obtain ⟨y,hy⟩ := hy
    obtain ⟨hz,ey⟩ := (mem_filter.mp hy).2
    obtain ⟨⟨i,l⟩,_,a,b,_,ea,eb⟩ := link_shadow ey
    have ha : A i a = x.1 := congrArg Prod.fst ea
    have hb : A i b = z := (congrArg Prod.fst eb).trans hz
    let f := fun ρ => (z,pointAt β (η i) (pathThrough β (η i).1 a x.2 ((η i).2.1 a) ρ) b)
    have hsub : Y ⊆ univ.image f := by
      intro w hw
      obtain ⟨he,ew⟩ := (mem_filter.mp hw).2
      obtain ⟨g,hx,hw'⟩ := shadow_same hA (link_shadow ew) ha (hb.trans he.symm)
      refine mem_image.mpr ⟨fun j => (g j).1,mem_univ _,Prod.ext he.symm ?_⟩
      unfold f
      rw [pathThrough_eq hx]
      exact hw'
    apply le_trans ((card_le_card hsub).trans card_image_le)
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Geo.card_dir,hc]
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    unfold Scale.b
    rw [←pow_mul,Nat.mul_comm 24 2,pow_mul,sq]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left q (Nat.sub_le _ _)) 24
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hy)).le.trans (Nat.zero_le _)

end
end PL567.Lift
end

section
/- Bounds for independent categorical, rather than Bernoulli, trials. -/
namespace PL567.Law
open Finset
open scoped Classical
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

omit [Fintype I] [DecidableEq I] in
theorem E_sum (D : Law A) {ι : Type} (X : Finset ι) (f : ι → A → ℝ) :
    D.E (fun a => ∑ i ∈ X, f i a) = ∑ i ∈ X, D.E (f i) := by
  simp only [E,mul_sum]
  rw [sum_comm]

theorem P_miss (D : I → Law A) (F : I → A → Prop) (S : Finset I) {c : ℝ}
    (h : ∀ i ∈ S, c ≤ (D i).P (F i)) :
    (pi D).P (fun t => ∀ i, ¬ F i (t i)) ≤ Real.exp (-(S.card:ℝ)*c) := by
  let b := fun i => if i ∈ S then -c else 0
  rw [P_pi D (fun i x => ¬ F i x)]
  have u (i : I) (_ : i ∈ (univ : Finset I)) :
      (D i).P (fun x => ¬ F i x) ≤ Real.exp (b i) := by
    unfold b
    split
    · next hi => linarith only [(D i).P_compl (F i),h i hi,Real.add_one_le_exp (-c)]
    · rw [Real.exp_zero]; exact P_le ..
  have t := prod_le_prod₀ (fun i _ => P_nn _ _) u
  rw [← Real.exp_sum] at t
  simpa [b,sum_ite_mem,neg_mul] using t

omit [Fintype I] [DecidableEq I] in
lemma mgf_short (D : Law A) (f : A → ℝ) {q : ℝ} (hq : 0 < q)
    (l : ∀ a, 0 ≤ f a) (u : ∀ a, f a ≤ q) :
    D.E (fun a => Real.exp ((1/(2*q)) * f a)) ≤ Real.exp ((1/q) * D.E f) := by
  apply le_trans _ (Real.add_one_le_exp _)
  rw [← D.E_scale]
  conv_rhs => rhs; rw [← D.E_const 1]
  rw [← D.E_add]
  apply E_mono
  intro a
  have h : 0 ≤ (1/(2*q)) * f a := mul_nonneg (by positivity) (l a)
  have b : (1/(2*q)) * f a ≤ 1/2 := by
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    linarith only [u a]
  let x := (1/(2*q)) * f a
  have low : 0 ≤ x := h
  have sh : x ≤ 1/2 := b
  refine le_trans (Real.exp_bound_div_one_sub_of_interval h (by linarith)) ?_
  rw [show (1/q) * f a = 2 * x by unfold x; field_simp]
  apply (div_le_iff₀ (by linarith only [b] : 0 < 1-1/(2*q)*f a)).mpr
  change 1 ≤ (2*x+1)*(1-x)
  nlinarith only [low,sh]

theorem P_upper (D : I → Law A) (f : I → A → ℝ) {q y : ℝ} (hq : 0 < q)
    (l : ∀ i a, 0 ≤ f i a) (u : ∀ i a, f i a ≤ q)
    (h : 4 * (∑ i, (D i).E (f i)) ≤ y) :
    (pi D).P (fun t => y < ∑ i, f i (t i)) ≤ Real.exp (-y/(4*q)) := by
  let r := 1/(2*q)
  have rp : 0 ≤ r := by unfold r; positivity
  have mg : (pi D).E (fun t => Real.exp (r * ∑ i, f i (t i))) ≤
      Real.exp (1/q * ∑ i, (D i).E (f i)) := by
    simp only [mul_sum,Real.exp_sum]
    rw [E_pi D (fun i a => Real.exp (r * f i a))]
    exact prod_le_prod₀
      (fun i _ => sum_nonneg fun a _ => mul_nonneg ((D i).nn _) (Real.exp_pos _).le)
      (fun i _ => mgf_short (D i) (f i) hq (l i) (u i))
  have bound : (pi D).P (fun t => y < ∑ i, f i (t i)) * Real.exp (r*y) ≤
      (pi D).E (fun t => Real.exp (r * ∑ i, f i (t i))) := by
    rw [mul_comm,P,← E_scale]
    apply E_mono
    intro t
    by_cases ht : y < ∑ i, f i (t i)
    · simp only [ht,ite_true,mul_one]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.le rp)
    · simp only [ht,ite_false,mul_zero]
      exact (Real.exp_pos _).le
  apply le_of_mul_le_mul_right _ (Real.exp_pos (r*y))
  refine (bound.trans mg).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold r
  field_simp
  linarith only [h]

end
end PL567.Law
end

section
/- Relative placement in P. Liu, Erdős 567 (2026-12-13), Lemma 6.1.
   We use only the relative permutation, hence do not need two copies of
   the probability space. The label-only assertions do not inspect any edges. -/
namespace PL567.Position
open Finset
open scoped Classical
noncomputable section

variable {U V : Type} [Fintype U]

def cnt (P : Equiv.Perm U → Prop) : ℝ :=
  ((univ.filter P).card : ℝ)

def fail (E : Equiv.Perm U → Prop) : ℝ :=
  cnt (fun σ => ¬ E σ) / Fintype.card (Equiv.Perm U)

theorem fail_symm (E : Equiv.Perm U → Prop) :
    fail (fun σ => E σ.symm) = fail E := by
  unfold fail cnt
  congr 2
  refine card_bij' (fun σ _ => σ.symm) (fun σ _ => σ.symm) ?_ ?_ ?_ ?_ <;> simp

omit [Fintype U] in
def Uniform (π π' : U → V) (q : ℕ) (σ : Equiv.Perm U) : Prop :=
  ∀ T : Finset U, T.card = Scale.t q →
    Scale.t q ≤ 3 * (T.image π).card ∨ Scale.t q ≤ 3 * (T.image (π' ∘ σ)).card

def Thin (π : U → V) (O : U → U → Prop) (q : ℕ) (σ : Equiv.Perm U) : Prop :=
  ∀ z v, ((univ.filter fun x => π x = z ∧ O v (σ x)).card : ℝ) ≤
    (Scale.M q : ℝ) / (q:ℝ)^9

def Meet (p p' : Frame U V) (q : ℕ) (σ : Equiv.Perm U) : Prop :=
  ∀ z w, ((univ.filter fun x => p.F z x ∧ p'.F w (σ x)).card : ℝ) ≤
    (Scale.h q : ℝ) / (q:ℝ)

def Sparse (O : U → U → Prop) (q : ℕ) : Prop :=
  ∀ v, ((univ.filter (O v)).card : ℝ) ≤ (Scale.N q : ℝ) / (q:ℝ)^13

def weight (q D : ℕ) : ℝ := Scale.activation q ^ 24 * Scale.d q / (D:ℝ)

def Stars (H : Finset (Finset (Finset U))) (C : ℝ) (q D : ℕ) : Prop :=
  H.card ≤ q ^ 800 ∧ ∀ S ∈ H, (S.card : ℝ) ≤ C * weight q D ∧
    ∃ c : U, (∀ T ∈ S, T.card ≤ q ∧ c ∈ T) ∧
      ∀ T ∈ S, ∀ T' ∈ S, T ≠ T' → ∀ x ∈ T, x ∈ T' → x = c

def Hit (O : U → U → Prop) (σ : Equiv.Perm U) (T : Finset U) : Prop :=
  ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ O (σ x) (σ y)

def Clean (H : Finset (Finset (Finset U))) (O : U → U → Prop)
    (q D : ℕ) (σ : Equiv.Perm U) : Prop :=
  ∀ S ∈ H, ((S.filter (Hit O σ)).card : ℝ) ≤ weight q D / (q:ℝ)

variable {I : Type}

lemma cnt_union (s : Finset I) (P : Equiv.Perm U → Prop)
    (Q : I → Equiv.Perm U → Prop) {b : ℝ}
    (cover : ∀ σ, P σ → ∃ i ∈ s, Q i σ)
    (bound : ∀ i ∈ s, cnt (Q i) ≤ b) :
    cnt P ≤ (s.card:ℝ) * b := by
  let B := fun i => univ.filter (Q i)
  have incl : univ.filter P ⊆ s.biUnion B := by
    intro σ h
    obtain ⟨i,hi,e⟩ := cover σ (mem_filter.mp h).2
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have t := (card_le_card incl).trans card_biUnion_le
  calc
    cnt P ≤ ((∑ i ∈ s, (B i).card : ℕ):ℝ) := by unfold cnt; exact_mod_cast t
    _ = ∑ i ∈ s, cnt (Q i) := by simp [B,cnt]
    _ ≤ ∑ _ ∈ s, b := sum_le_sum bound
    _ = _ := by simp

lemma fail_le (E : Equiv.Perm U → Prop) {b : ℝ}
    (h : cnt (fun σ => ¬ E σ) ≤ (Fintype.card (Equiv.Perm U) : ℝ)*b) :
    fail E ≤ b := by
  refine (div_le_iff₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm U)) :
    (0:ℝ) < Fintype.card (Equiv.Perm U))).mpr ?_
  rw [mul_comm]
  exact h

end
end PL567.Position
end

section
namespace PL567.Lift
open Finset
open scoped Classical
noncomputable section

variable {I S K V : Type} [Field K]

def cells [Fintype I] [Fintype S] (β : K) (A : I → S ↪ V) (G : SimpleGraph S)
    (η : I → Draw S K) (z : V) (p : Fin 24 → Geo.Cell K)
    (P : Fin 24 → Finset (Geo.Dir K)) : ℕ :=
  ∑ i : I, ∑ s : S with A i s = z, countCells β G (η i) s p P

def lines [Fintype I] [Fintype S] (β : K) (A : I → S ↪ V)
    (η : I → Draw S K) (z : V) (l : Path K) : ℕ :=
  ∑ i : I, ∑ s : S with A i s = z, if lineOn β (η i) s l then 1 else 0

structure Stats [Fintype I] [Fintype S] (β : K) (A : I → S ↪ V) (G : SimpleGraph S)
    (η : I → Draw S K) (q D : ℕ) : Prop where
  cellCap : ∀ z p P, (∀ i, ((P : Fin 24 → Finset (Geo.Dir K)) i).card ≤ 2) →
    (cells β A G η z p P : ℝ) ≤ (2:ℝ)^32 * Scale.d q / (Scale.b q : ℝ) *
      (Scale.activation q)^(∑ i, (P i).card)
  lineCap : ∀ z l, (lines β A η z l : ℝ) ≤ 16 * Position.weight q D

end
end PL567.Lift
end

section
namespace PL567.Lift
open Finset RandomBlock Scale
open scoped Classical
noncomputable section

variable {I S K V X : Type} [Fintype S] [Fintype V] [Fintype X]
  {q D : ℕ} {U : Finset (S ↪ V)}

def total (U : Finset (S ↪ V)) (z : V) (f : S → X → ℕ) (η : U → X) : ℕ :=
  ∑ i : U, ∑ a : S with i.val a = z, f a (η i)

theorem inc_count (U : Finset (S ↪ V)) (z : V) :
    (∑ i : U, (univ.filter fun a : S => i.val a = z).card) ≤
    (U ∩ contain S {z}).card := by
  let J := fun i : U => univ.filter fun a : S => i.val a = z
  let T := univ.filter fun i : U => (J i).Nonempty
  have sub : T.card ≤ (U ∩ contain S {z}).card := by
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro i hi
    obtain ⟨a,ha⟩ := (mem_filter.mp hi).2
    exact mem_inter.mpr ⟨i.prop,(mem_contain _).mpr
      (singleton_subset_iff.mpr ((mem_labels _).mpr ⟨a,(mem_filter.mp ha).2⟩))⟩
  apply le_trans _ sub
  have h (i : U) : (J i).card ≤ if (J i).Nonempty then 1 else 0 := by
    split
    · apply card_le_one.mpr
      intro a ha b hb
      exact i.val.injective (((mem_filter.mp ha).2).trans (mem_filter.mp hb).2.symm)
    · next hn => simp [not_nonempty_iff_eq_empty.mp hn]
  exact (sum_le_sum (s:=univ) fun i _ => h i).trans (by rw [←sum_filter]; simp [T])

theorem P_total (size : Size q D) (hs : Fintype.card S = q) (g : Good q D U)
    (z : V) (L : Law X) (f : S → X → ℕ) {m y : ℝ} (hm : 0 ≤ m)
    (small : ∀ a x, f a x ≤ q) (avg : ∀ a, L.E (fun x => (f a x:ℝ)) ≤ m)
    (high : 4 * (2 * mu q D * m) ≤ y) (large : (q:ℝ)^7 ≤ y) :
    (Law.pi fun _ : U => L).P (fun η => y < (total U z f η:ℝ)) ≤ Real.exp (-(q:ℝ)^4) := by
  let J := fun i : U => univ.filter fun a : S => i.val a = z
  let F := fun (i : U) (x : X) => ∑ a ∈ J i, (f a x:ℝ)
  have nn (i : U) (x : X) : 0 ≤ F i x := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have cc (i : U) (x : X) : F i x ≤ (q:ℝ)^2 := by
    apply le_trans (sum_le_sum (s:=J i) fun a _ => Nat.cast_le.mpr (small a x))
    rw [sum_const,nsmul_eq_mul,pow_two]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_univ _).trans hs.le)) (Nat.cast_nonneg _)
  have eff : ∑ i : U, L.E (F i) ≤ 2 * mu q D * m := by
    have e (i : U) : L.E (F i) ≤ ((J i).card:ℝ) * m := by
      unfold F
      rw [Law.E_sum L (J i) (fun a x => (f a x:ℝ))]
      refine (sum_le_sum fun a _ => avg a).trans ?_
      rw [sum_const,nsmul_eq_mul]
    apply le_trans (sum_le_sum (s:=univ) fun i _ => e i)
    rw [←sum_mul,← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (inc_count U z)).trans
      (Sound.occurrences g z)) hm
  have hi := Law.P_upper (fun _ : U => L) F (pow_pos size.pos 2) nn cc
    ((mul_le_mul_of_nonneg_left eff (by norm_num : (0:ℝ) ≤ 4)).trans high)
  have conv : (fun η => y < (total U z f η:ℝ)) = fun η => y < ∑ i, F i (η i) := by
    funext η
    simp only [F,J,total,Nat.cast_sum]
  rw [conv]
  apply hi.trans (Real.exp_le_exp.mpr ?_)
  rw [div_le_iff₀ (show (0:ℝ) < 4*q^2 by have := size.pos; positivity)]
  have b := mul_le_mul_of_nonneg_left size.q4 (pow_nonneg size.pos.le 6)
  rw [← pow_succ] at b
  change (q:ℝ)^6 * 4 ≤ (q:ℝ)^7 at b
  linarith only [b,large]

lemma prices (size : Size q D) (j : ℕ) (hj : j ≤ 48) :
    4 * (2*mu q D * (2*(D:ℝ) * ((2/(q:ℝ))^24 * activation q ^ j))) ≤
      2^32 * d q / (b q:ℝ) * activation q ^ j ∧
    (q:ℝ)^7 ≤ 2^32 * d q / (b q:ℝ) * activation q ^ j := by
  have hp := size.pos
  have hD : (0:ℝ) < D := by exact_mod_cast (show 0 < D from Nat.lt_of_lt_of_le (by decide) size.degree)
  have hd : 0 < d q := by unfold d; positivity
  have ha : 0 < activation q := by unfold activation; positivity
  constructor
  · unfold mu b
    rw [Nat.cast_pow,div_pow]
    field_simp
    norm_num
  · have v : (q:ℝ)^7 ≤ d q / (b q:ℝ) * activation q ^ 48 := by
      unfold d b activation
      rw [Nat.cast_pow,←Real.rpow_sub_natCast hp.ne',←Real.rpow_mul_natCast hp.le,
        ←Real.rpow_add hp,←Real.rpow_natCast _ 7]
      exact Real.rpow_le_rpow_of_exponent_le size.q1 (by norm_num [a,eta,gamma])
    apply v.trans
    have h1 : activation q ≤ 1 := (activation_valid q (show 1≤q by have := size.seed; omega) ()).2
    exact mul_le_mul (div_le_div_of_nonneg_right (le_mul_of_one_le_left hd.le (by norm_num))
      (Nat.cast_nonneg _)) (pow_le_pow_of_le_one ha.le h1 hj) (by positivity) (by positivity)

lemma line_prices (size : Size q D) :
    4 * (2*mu q D * (activation q ^ 24)) ≤ 16 * Position.weight q D ∧
    (q:ℝ)^7 ≤ 16 * Position.weight q D := by
  have hp := size.pos
  have hD : (0:ℝ) < D := by exact_mod_cast (show 0 < D from Nat.lt_of_lt_of_le (by decide) size.degree)
  have hd : 0 < d q := by unfold d; positivity
  have ha : 0 < activation q := by unfold activation; positivity
  constructor
  · unfold mu Position.weight
    field_simp
    norm_num
  · have v : (q:ℝ)^7 ≤ activation q ^ 24 * d q / (q:ℝ) := by
      unfold d activation
      rw [←Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,← Real.rpow_sub_one hp.ne',
        ←Real.rpow_natCast _ 7]
      exact Real.rpow_le_rpow_of_exponent_le size.q1 (by norm_num [a,eta,gamma])
    apply v.trans
    unfold Position.weight
    exact (div_le_div_of_nonneg_left (by positivity) hD (Nat.cast_le.mpr size.max)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))

end
end PL567.Lift
end

section
/- P. Liu, December 2026: the numerical union bound in Lemma 6.2.
   We count sequences of length t, padding nonempty sets by repetition. -/
namespace PL567.Position
open Filter Scale
noncomputable section

def u (q : ℕ) := (t q:ℝ)^2 / (q:ℝ)^(gamma/2)
def hit (q : ℕ) := activation q ^ 24 / (2^25*(b q:ℝ))

theorem hit_le {q : ℕ} (hp : 1 ≤ q) : hit q ≤ 1/8 := by
  have h₁ : (1:ℝ) ≤ q := by exact_mod_cast hp
  have h₂ : (1:ℝ) ≤ b q := by rw [b,Nat.cast_pow];exact one_le_pow₀ h₁
  have h₃ : activation q ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h₁ (by norm_num [a,eta,gamma])
  have h₄ : activation q ^ 24 ≤ 1 := pow_le_one₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) h₃
  rw [hit,div_le_iff₀ (by linarith : 0 < (2:ℝ)^25 * b q)]
  linarith only [h₂,h₄]

lemma target_expansion {q : ℕ} (hp : 1 ≤ q) :
    u q * d q / (8*(n q:ℝ)) * hit q =
      ((t q:ℝ)^2 / x q) * ((q:ℝ)^(gamma/2 - 2*eta) / 2^28) := by
  have p : (0:ℝ) < q := by exact_mod_cast (show 0 < q from hp)
  have px : 0 < x q := Real.rpow_pos_of_pos p _
  have npos : 0 < (n q:ℝ) := by rw [n,Nat.cast_pow];positivity
  have bpos : 0 < (b q:ℝ) := by rw [b,Nat.cast_pow];positivity
  have r : (q:ℝ)^(gamma/2) > 0 := Real.rpow_pos_of_pos p _
  have r' : (q:ℝ)^(2*eta) > 0 := Real.rpow_pos_of_pos p _
  calc
    _ = (t q:ℝ)^2 * (d q * (b q:ℝ)^2 * activation q ^ 24) /
        ((q:ℝ)^(gamma/2) * (N q:ℝ) * 2^28) := by
      rw [hit,u,N,M,Nat.cast_mul,Nat.cast_pow]
      field_simp
      ring
    _ = _ := by
      rw [active hp,quadratic hp,Real.rpow_sub p,show gamma = gamma/2 + gamma/2 by ring,
        Real.rpow_add p]
      field_simp
      ring

lemma log_saving {e : ℝ} (pe : 0 < e) : ∀ᶠ q : ℕ in atTop,
    Real.log (N q) + 200 ≤ (q:ℝ)^e / 2^28 := by
  have l := (isLittleO_log_rpow_atTop pe).bound
    (by norm_num : (0:ℝ) < 1 / (2^29 * 672))
  have t₀ : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t₀.eventually l,t₀.eventually ((tendsto_rpow_atTop pe).eventually
    (eventually_ge_atTop (200 * (2:ℝ)^29))),eventually_ge_atTop 1] with q h k hq
  have h₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  change ‖Real.log (q:ℝ)‖ ≤ _ * ‖(q:ℝ)^e‖ at h
  change 200 * (2:ℝ)^29 ≤ (q:ℝ)^e at k
  rw [Real.norm_of_nonneg (Real.log_nonneg h₁),Real.norm_of_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h
  rw [N_eq,Nat.cast_pow,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [h,k]

lemma exp_budget {m : ℕ} {R v : ℝ} (mp : 0 < m) (rp : 0 < R)
    (hv : (m:ℝ)*(Real.log R + 200) ≤ v) :
    R^m * Real.exp (-v) ≤ 1/200 := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from mp)
  have full : R^m = Real.exp ((m:ℝ) * Real.log R) := by
    rw [Real.exp_nat_mul,Real.exp_log rp]
  rw [full,←Real.exp_add]
  calc
    _ ≤ Real.exp (-200) := Real.exp_le_exp.mpr (by linarith only [hm,hv])
    _ ≤ _ := by
      rw [Real.exp_neg,← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
        (by linarith only [Real.add_one_le_exp 200])

theorem target_small : ∀ᶠ q : ℕ in atTop,
    (N q:ℝ)^(t q) * (Real.exp (-(u q * d q)/(64*(n q:ℝ))) +
      Real.exp (-(u q * d q)/(8*(n q:ℝ)) * hit q)) ≤ 1/100 := by
  filter_upwards [eventually_ge_atTop 1,log_saving
    (by norm_num [gamma,eta] : 0 < gamma/2 - 2*eta)] with q hp save
  have p : (0:ℝ) < q := by exact_mod_cast (show 0 < q from hp)
  have px : 0 < x q := Real.rpow_pos_of_pos p _
  have pt : 0 < (t q:ℝ) := px.trans_le (x_le q)
  have pn : 0 < (N q:ℝ) := by rw [N_eq,Nat.cast_pow];positivity
  have a : (t q:ℝ)*(Real.log (N q) + 200) ≤ u q * d q / (8*(n q:ℝ)) * hit q := by
    rw [target_expansion hp]
    refine (mul_le_mul_of_nonneg_left save pt.le).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [le_div_iff₀ px,sq]
    exact mul_le_mul_of_nonneg_left (x_le q) pt.le
  have b₀ : 0 ≤ u q * d q / (8*(n q:ℝ)) := by unfold u d; positivity
  have b : (t q:ℝ)*(Real.log (N q) + 200) ≤ u q * d q / (64*(n q:ℝ)) := by
    refine a.trans ((mul_le_mul_of_nonneg_left (hit_le hp) b₀).trans ?_)
    rw [mul_one_div,div_div,show 8*(n q:ℝ)*8 = 64*(n q:ℝ) by ring]
  have pt' : 0 < t q := by exact_mod_cast pt
  rw [mul_add,neg_div,neg_div,neg_mul]
  linarith only [exp_budget pt' pn b,exp_budget pt' pn a]

end
end PL567.Position
end

section
/- P. Liu, Erdős 567, Lemma 6.2. Conditional estimate given a fixed
   set of label blocks and a fixed placement against the blocking graph. -/

namespace PL567.Lift
open Finset Scale RandomBlock
open scoped Classical
noncomputable section

variable {S K V : Type} [Field K] [Fintype S] [Fintype K] [Fintype V] [Nonempty (S ≃ K)]

def targets (T : Finset (V × Addr K)) (O : (V × Addr K) → (V × Addr K) → Prop)
    (σ : Equiv.Perm (V × Addr K)) : Finset (V × V) :=
  ((T ×ˢ T).filter fun p => ¬ O (σ p.1) (σ p.2)).image (fun e => (e.1.1,e.2.1))

def restricted (O : (V × Addr K) → (V × Addr K) → Prop)
    (σ : Equiv.Perm (V × Addr K)) (e : S ↪ V) :
    S → Addr K → S → Addr K → Prop :=
  fun a x b y => O (σ (e a,x)) (σ (e b,y))

def captures (β : K) (G : SimpleGraph S) (T : Finset (V × Addr K))
    (O : (V × Addr K) → (V × Addr K) → Prop)
    (σ : Equiv.Perm (V × Addr K)) (e : S ↪ V) (ω : Draw S K) : Prop :=
  ∃ x ∈ T, ∃ y ∈ T, ∃ a b, G.Adj a b ∧ e a = x.1 ∧ e b = y.1 ∧
    ∃ tag, kept (restricted O σ e) β a b x.2 y.2 ω tag

variable {q : ℕ} {G : SimpleGraph S} {T : Finset (V × Addr K)}
  {O : (V × Addr K) → (V × Addr K) → Prop} {σ : Equiv.Perm (V × Addr K)}
  {e : S ↪ V}

omit [Field K] [Fintype S] [Nonempty (S ≃ K)] in
lemma restriction_thin (thin : Position.Thin Prod.fst O q σ)
    (e : S ↪ V) (a : S) (t : Addr K) (b : S) :
    ((univ.filter (restricted O σ e a t b)).card:ℝ) ≤ (M q:ℝ) / (q:ℝ)^9 := by
  refine le_trans (Nat.cast_le.mpr ?_) (thin (e b) (σ (e a,t)))
  apply card_le_card_of_injOn (fun y => (e b,y))
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,rfl,(mem_filter.mp hy).2⟩
  · intro _ _ _ _ h
    exact congrArg Prod.snd h

lemma capture_prob (β : K) (he : 1 ≤ q) (hq : 2 ≤ q)
    (hs : Fintype.card S = q) (hk : Fintype.card K = q)
    (sym : ∀ ⦃x y⦄, O x y → O y x) (thin : Position.Thin Prod.fst O q σ)
    (h : e ∈ target G (T.image Prod.fst) (targets T O σ)) :
    Position.hit q ≤ (random S K q he).P (captures β G T O σ e) := by
  obtain ⟨p,hp,ha⟩ := mem_target.mp h
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hp
  obtain ⟨hT,hfree⟩ := mem_filter.mp hxy
  obtain ⟨hx,hy⟩ := mem_product.mp hT
  obtain ⟨a,b,hab,ha,hb⟩ := (mem_exact.mp ha).1
  change e a = x.1 at ha
  change e b = y.1 at hb
  change ¬ O (σ x) (σ y) at hfree
  have hu : ¬ restricted O σ e a x.2 b y.2 := by simpa [restricted,ha,hb] using hfree
  refine (keep_bound q he β hab.ne hu (fun _ _ _ _ h => sym h)
    (restriction_thin thin e) hs hk hq).trans ?_
  exact Law.P_mono fun ω h => ⟨x,hx,y,hy,a,b,hab,ha,hb,h⟩

omit [Fintype S] [Fintype V] [Fintype K] [Nonempty (S ≃ K)] in
lemma captures_edge (β : K) (W : Finset (S ↪ V)) (η : W → Draw S K) (i : W)
    (h : captures β G T O σ i.val (η i)) :
    ∃ x ∈ T, ∃ y ∈ T,
      (Copies (atlas β (fun j : W => j.val) η) G
        (fun k => allowed η k ∧ Keep (atlas β (fun j : W => j.val) η)
          (fun x y => O (σ x) (σ y)) k)).Adj x y := by
  obtain ⟨x,hx,y,hy,a,b,hab,ha,hb,l,hl,hu,hv,ho⟩ := h
  exact ⟨x,hx,y,hy,(i,l),⟨hl,ho⟩,a,b,hab,Prod.ext ha hu,Prod.ext hb hv⟩

lemma sub_count (W A : Finset (S ↪ V)) :
    (univ.filter fun i : W => i.val ∈ A).card = (W ∩ A).card := by
  refine card_bij (fun i _ => i.val)
    (fun i hi => mem_inter.mpr ⟨i.property,(mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h => Subtype.ext h) ?_
  intro i hi
  exact ⟨⟨i,(mem_inter.mp hi).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hi).2⟩,rfl⟩

theorem fixed_miss (β : K) (G : SimpleGraph S) (T : Finset (V × Addr K))
    (O : (V × Addr K) → (V × Addr K) → Prop) (σ : Equiv.Perm (V × Addr K))
    (W : Finset (S ↪ V)) (he : 1 ≤ q) (hq : 2 ≤ q)
    (hs : Fintype.card S = q) (hk : Fintype.card K = q)
    (sym : ∀ ⦃x y⦄, O x y → O y x) (thin : Position.Thin Prod.fst O q σ)
    (enough : Position.u q * d q / (8 * (n q:ℝ)) ≤
      ((W ∩ target G (T.image Prod.fst) (targets T O σ)).card:ℝ)) :
    (Law.pi fun _ : W => random S K q he).P (fun η =>
      ∀ x ∈ T, ∀ y ∈ T, ¬ (Copies (atlas β (fun j : W => j.val) η) G
        (fun k => allowed η k ∧ Keep (atlas β (fun j : W => j.val) η)
          (fun x y => O (σ x) (σ y)) k)).Adj x y) ≤
      Real.exp (-(Position.u q * d q / (8 * (n q:ℝ))) * Position.hit q) := by
  let D := fun _ : W => random S K q he
  let F := fun i : W => captures β G T O σ i.val
  let A := target G (T.image Prod.fst) (targets T O σ)
  let H := univ.filter fun i : W => i.val ∈ A
  have hp : ∀ i ∈ H, Position.hit q ≤ (D i).P (F i) :=
    fun i hi => capture_prob β he hq hs hk sym thin (mem_filter.mp hi).2
  refine le_trans (Law.P_mono ?_) ((Law.P_miss D F H hp).trans (Real.exp_le_exp.mpr ?_))
  · intro η ha i hi
    obtain ⟨x,hx,y,hy,hadj⟩ := captures_edge β W η i hi
    exact ha x hx y hy hadj
  · have hH : H.card = (W ∩ A).card := sub_count W A
    rw [hH]
    exact mul_le_mul_of_nonneg_right (neg_le_neg enough)
      (div_nonneg (pow_nonneg (activation_valid q he (A:=Unit) ()).1 _) (by positivity))

end
end PL567.Lift
end
