import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part025
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part024

-- WindowCollision
section
open Finset
open scoped Classical BigOperators ComplexConjugate Matrix.Norms.L2Operator
namespace Seven
noncomputable section
namespace Window

variable {I Ω G : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype Ω] [Nonempty Ω] [AddCommGroup G] {k : ℕ}

def Alone (p q : Fin k → I) : Prop :=
  ∃ j, (∀ i, i ≠ j → p i ≠ p j) ∧ ∀ i, q i ≠ p j

def Regular (k : ℕ) (u : I → G) : Prop :=
  ∀ p q : Fin k → I, path u p = path u q → ¬Alone p q

omit [Fintype I] [Nonempty I] in
lemma repeat_count (p q : Fin k → I) (hp : ¬Alone p q) (hq : ¬Alone q p) :
    #(univ.image p ∪ univ.image q) ≤ k := by
  let S := univ.image p ∪ univ.image q
  let N (p : Fin k → I) (b : I) := #{i | p i = b}
  have ht (p q : Fin k → I) (h : ¬Alone p q) (j) : 2 ≤ N p (p j) + N q (p j) := by
    have hm : j ∈ univ.filter (fun i => p i = p j) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have h₁ : 0 < N p (p j) := card_pos.mpr ⟨j,hm⟩
    by_contra! h'
    have h₂ : N p (p j) = 1 := by omega
    obtain ⟨m,he⟩ := card_eq_one.mp h₂
    have hj := mem_singleton.mp (he ▸ hm : j ∈ ({m} : Finset _))
    apply h
    refine ⟨j,?_,?_⟩
    · intro i hi hpi
      have hh : i ∈ univ.filter (fun i => p i = p j) := mem_filter.mpr ⟨mem_univ _,hpi⟩
      rw [he,mem_singleton] at hh
      exact hi (hh.trans hj.symm)
    intro i hi
    have h₃ : 0 < N q (p j) := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    omega
  have h₂ (b) (hb : b ∈ S) : 2 ≤ N p b + N q b := by
    rcases mem_union.mp hb with h|h
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact ht p q hp j
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    rw [add_comm]
    exact ht q p hq j
  have h₁ : ∑ b ∈ S, N p b = k := by
    have h : ((univ : Finset (Fin k)) : Set (Fin k)).MapsTo p S :=
      fun j _ => mem_union_left _ (mem_image_of_mem p (mem_univ j))
    exact (card_eq_sum_card_fiberwise (s := univ) (t := S) h).symm.trans
      (by simp)
  have h₃ : ∑ b ∈ S, N q b = k := by
    have h : ((univ : Finset (Fin k)) : Set (Fin k)).MapsTo q S :=
      fun j _ => mem_union_right _ (mem_image_of_mem q (mem_univ j))
    exact (card_eq_sum_card_fiberwise (s := univ) (t := S) h).symm.trans
      (by simp)
  have h := sum_le_sum h₂
  rw [sum_const,smul_eq_mul,sum_add_distrib,h₁,h₃] at h
  change S.card ≤ k
  omega

abbrev Paths (k : ℕ) (I : Type*) := (Fin k → I) × (Fin k → I)

lemma path_count (u : I → G) (hu : Regular k u) :
    #{p : Paths k I | path u p.1 = path u p.2} ≤
      (Fintype.card I)^k * (k^k * k^k) := by
  let encode (w : (Fin k → I) × Paths k (Fin k)) : Paths k I :=
    (w.1 ∘ w.2.1, w.1 ∘ w.2.2)
  have hsub : univ.filter (fun p : Paths k I => path u p.1 = path u p.2) ⊆
      univ.image encode := by
    intro p hp
    have he := (mem_filter.mp hp).2
    let S := univ.image p.1 ∪ univ.image p.2
    have hS : S.card ≤ k := repeat_count _ _ (hu _ _ he) (hu _ _ he.symm)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (↑S) ≤ Fintype.card (Fin k) by simpa using hS)
    let w := Function.extend e Subtype.val (fun _ => Classical.arbitrary I)
    let a (j) : S := ⟨p.1 j,mem_union_left _ (mem_image_of_mem p.1 (mem_univ j))⟩
    let b (j) : S := ⟨p.2 j,mem_union_right _ (mem_image_of_mem p.2 (mem_univ j))⟩
    refine mem_image.mpr ⟨(w,e ∘ a,e ∘ b),mem_univ _,Prod.ext ?_ ?_⟩
    · exact funext fun j => e.injective.extend_apply Subtype.val (fun _ => Classical.arbitrary I) (a j)
    exact funext fun j => e.injective.extend_apply Subtype.val (fun _ => Classical.arbitrary I) (b j)
  refine ((card_le_card hsub).trans card_image_le).trans_eq ?_
  simp [Paths]

omit [Nonempty I] in
lemma single_prob (g : Ω → G) {d : ℝ}
    (h : ∀ b, prob (fun x => g x = b) ≤ d)
    (p q : Fin k → I) (hp : Alone p q) :
    prob (fun x : I → Ω => path (g ∘ x) p = path (g ∘ x) q) ≤ d := by
  obtain ⟨j,ha,hb⟩ := hp
  rw [prob,resample (p j)]
  refine expect_le univ_nonempty fun x _ => ?_
  let a := ∑ i ∈ univ.erase j, g (x (p i))
  let b := ∑ i, g (x (q i))
  refine le_trans ?_ (h (b-a))
  unfold prob
  refine expect_le_expect fun y _ => ?_
  have h₁ : path (g ∘ Function.update x (p j) y) p = g y + a := by
    rw [path,← add_sum_erase _ _ (mem_univ j)]
    simp only [Function.comp_apply,Function.update_self]
    exact congrArg (g y + ·) (sum_congr rfl fun i hi =>
      congrArg g (Function.update_of_ne (ha i (mem_erase.mp hi).1) _ _))
  have h₂ : path (g ∘ Function.update x (p j) y) q = b := by
    simp only [path,Function.comp_apply,Function.update_of_ne (hb _),b]
  rw [h₁,h₂,←eq_sub_iff_add_eq]

omit [Nonempty I] in
lemma irregular_prob (g : Ω → G) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ b, prob (fun x => g x = b) ≤ d) :
    prob (fun x : I → Ω => ¬ Regular k (g ∘ x)) ≤
      ((Fintype.card I:ℝ)^k * (Fintype.card I:ℝ)^k) * d := by
  let bad (p : Paths k I) (x : I → Ω) :=
    path (g ∘ x) p.1 = path (g ∘ x) p.2 ∧ Alone p.1 p.2
  rw [← show ((Fintype.card (Paths k I)):ℝ) = (Fintype.card I:ℝ)^k * (Fintype.card I:ℝ)^k
    by simp [Paths],← card_univ]
  refine prob_union univ bad ?_ ?_
  · intro x hx
    unfold Regular at hx
    push Not at hx
    obtain ⟨p,q,he,ha⟩ := hx
    exact ⟨(p,q),mem_univ _,he,ha⟩
  intro p _
  by_cases h' : Alone p.1 p.2
  · exact (prob_mono (fun _ hh => hh.1)).trans (single_prob g h p.1 p.2 h')
  simpa [prob,bad,h'] using hd

variable [Fintype G]

omit [DecidableEq I] [Nonempty I] in
lemma orthogonal_pairs (u : I → G) (a : I → ℂ) (ha : ∀ i, ‖a i‖ = 1) :
    (𝔼 χ, ‖∑ i, a i * (χ : AddChar G ℂ) (u i)‖^2) ≤
      (#{p : I × I | u p.1 = u p.2}:ℝ) := by
  let z (p : I × I) := if u p.1 = u p.2 then a p.1 * conj (a p.2) else 0
  have h (χ : AddChar G ℂ) :
      ((‖∑ i, a i * χ (u i)‖^2:ℝ):ℂ) =
       ∑ p : I × I, (a p.1 * conj (a p.2)) * χ (u p.1 - u p.2) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [map_mul,AddChar.map_sub_eq_div,div_eq_mul_inv,AddChar.inv_apply_eq_conj]
    ring
  have he : ((𝔼 χ : AddChar G ℂ, ‖∑ i, a i * χ (u i)‖^2:ℝ):ℂ) = ∑ p, z p := by
    rw [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_natCast,← Fintype.expect_eq_sum_div_card]
    simp_rw [h]
    rw [expect_sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_expect,AddChar.expect_apply_eq_ite,sub_eq_zero]
    simp [z]
  have hn := norm_sum_le univ z
  rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (expect_nonneg
    fun _ _ => sq_nonneg _)] at hn
  refine hn.trans_eq ?_
  have hz (p : I × I) : ‖z p‖ = if u p.1 = u p.2 then 1 else 0 := by
    unfold z
    split <;> simp [ha]
  simp [hz]

def repeatCost (k : ℕ) := (k:ℝ)^k * (k:ℝ)^k

lemma regular_moment (u : I → G) (a : I → ℂ)
    (hu : Regular k u) (ha : ∀ i, ‖a i‖ = 1) :
    (𝔼 χ, ‖blockValue u a χ‖^(2*k)) ≤ repeatCost k / (Fintype.card I:ℝ)^k := by
  let w (p : Fin k → I) := ∏ j, a (p j)
  have hw (p) : ‖w p‖ = 1 := by simp [w,norm_prod,ha]
  have he (χ : AddChar G ℂ) : ‖blockValue u a χ‖^(2*k) =
      ‖∑ p, w p * χ (path u p)‖^2 / ((Fintype.card I:ℝ)^k)^2 := by
    rw [mul_comm 2 k,pow_mul,← norm_pow,blockValue,path_product]
    simp only [prod_mul_distrib,sparse_char_sum,Fintype.expect_eq_sum_div_card,
      norm_div,div_pow,norm_pow,Complex.norm_natCast,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    rfl
  simp_rw [he]
  rw [← expect_div]
  refine (div_le_div_of_nonneg_right ((orthogonal_pairs (path u) w hw).trans
    (Nat.cast_le.mpr (path_count u hu))) (by positivity)).trans_eq ?_
  have hc : (Fintype.card I:ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_mul,Nat.cast_pow,repeatCost]
  field_simp

def rare (k : ℕ) (g : Ω → G) (x : I → Ω) : Prop := ¬Regular k (g ∘ x)
def reject (r k : ℕ) (g : Ω → G) (x : Batch r Ω) : Prop :=
  r^23 ≤ #{j | rare k g (x j)}

def collisionCost (k : ℕ) := 4^k * (repeatCost k + 1)

variable {r : ℕ} [NeZero r]
omit [Fintype Ω] [Nonempty Ω] in
lemma regular_bound (g : Ω → G) (x : Batch r Ω) (a : Batch r ℂ)
    (hx : ¬reject r k g x) (ha : ∀ j i, ‖a j i‖ = 1) :
    (𝔼 χ, ‖batchValue g x a χ‖^(2*k)) ≤ collisionCost k / (r:ℝ)^k := by
  let U (j : Fin (r^24)) (χ : AddChar G ℂ) :=
    if rare k g (x j) then (0:ℂ) else blockValue (g ∘ x j) (a j) χ
  let W (j : Fin (r^24)) (χ : AddChar G ℂ) :=
    if rare k g (x j) then blockValue (g ∘ x j) (a j) χ else 0
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hU : (𝔼 χ, ‖𝔼 j, U j χ‖^(2*k)) ≤ repeatCost k / (r:ℝ)^k := by
    refine (expect_le_expect (s := univ) fun χ _ => norm_pow_expect (fun j => U j χ) (2*k)).trans ?_
    rw [expect_comm]
    refine expect_le univ_nonempty fun j _ => ?_
    by_cases hb : rare k g (x j)
    · by_cases hk : k = 0
      · subst k
        norm_num [repeatCost]
      simp [U,hb,hk,repeatCost]
      positivity
    simp only [U,ite_eq_right hb]
    have hh : Regular k (g ∘ x j) := by_contra hb
    simpa using regular_moment _ _ hh (ha j)
  have hW (χ : AddChar G ℂ) : ‖𝔼 j, W j χ‖ ≤ 1/(r:ℝ) := by
    refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
    have h (j : Fin (r^24)) : ‖W j χ‖ ≤ if rare k g (x j) then (1:ℝ) else 0 := by
      unfold W
      split
      · exact block_le_one _ _ (ha j) _
      simp
    refine (expect_le_expect (s := univ) fun j _ => h j).trans ?_
    rw [Fintype.expect_eq_sum_div_card,← sum_filter,sum_const,Fintype.card_fin,
      nsmul_eq_mul,mul_one,Nat.cast_pow,div_le_div_iff₀ (by positivity) hr]
    unfold reject at hx
    have h' := (Nat.cast_le (α := ℝ)).mpr (lt_of_not_ge hx).le
    rw [Nat.cast_pow] at h'
    refine (mul_le_mul_of_nonneg_right h' hr.le).trans_eq ?_
    ring
  have hh (χ : AddChar G ℂ) :
      ‖batchValue g x a χ‖^(2*k) ≤ 4^k*(‖𝔼 j, U j χ‖^(2*k) + (1/(r:ℝ))^(2*k)) := by
    have he : batchValue g x a χ = (𝔼 j, U j χ)+(𝔼 j, W j χ) := by
      rw [← expect_add_distrib]
      exact expect_congr rfl fun j _ => by simp only [U,W]; split <;> simp
    rw [he]
    exact two_pow_sum (norm_nonneg _) (norm_nonneg _) (by positivity)
      ((norm_add_le _ _).trans (add_le_add le_rfl (hW χ))) k
  refine (expect_le_expect (s := univ) fun χ _ => hh χ).trans ?_
  rw [← mul_expect,expect_add_distrib,Fintype.expect_const,collisionCost,mul_div_assoc,add_div]
  refine mul_le_mul_of_nonneg_left (add_le_add hU ?_) (by positivity)
  rw [div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀
    (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne r))) (by omega))

omit [Fintype Ω] [Nonempty Ω] in
lemma regular_sampled (g : Ω → G) (x : Batch r Ω) (a : SampleIndex r → ℂ)
    (hx : ¬reject r k g x) (ha : ∀ i, ‖a i‖ = 1) :
    (𝔼 χ : AddChar G ℂ, ‖𝔼 i, a i * χ (g (batchAt x i))‖^(2*k)) ≤
      collisionCost k / (r:ℝ)^k := by
  have he (χ : AddChar G ℂ) :
      (𝔼 i, a i * χ (g (batchAt x i))) =
      batchValue g x (fun j i => a (j,i)) χ := by
    simp only [batchValue,blockValue,batchAt,Function.comp_apply,Fintype.expect_eq_sum_div_card,
      Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
    rw [div_div,mul_comm]
  simp_rw [he]
  exact regular_bound g x _ hx (fun _ _ => ha _)


lemma many_rare {J : Type*} [Fintype J] [DecidableEq J] (p : Ω → Prop)
    {d : ℝ} (hd : 0 ≤ d) (h : prob p ≤ d) (n : ℕ) :
    prob (fun x : J → Ω => n ≤ #{j | p (x j)}) ≤ ((Fintype.card J:ℝ)*d)^n := by
  let E := (univ : Finset J).powersetCard n
  let f (s : Finset J) (x : J → Ω) := ∀ j ∈ s, p (x j)
  have hh (x : J → Ω) (hx : n ≤ #{j | p (x j)}) : ∃ s ∈ E, f s x := by
    obtain ⟨s,hs,he⟩ := exists_subset_card_eq hx
    exact ⟨s,mem_powersetCard.mpr ⟨subset_univ _,he⟩,fun _ hj => (mem_filter.mp (hs hj)).2⟩
  rw [mul_pow]
  refine (prob_union E f hh (r := d^n) ?_).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · intro s hs
    rw [← (mem_powersetCard.mp hs).2,← show (fun x : J → Ω => ∀ j ∈ s,p (x j)) =
      f s from rfl,prob_indep]
    exact pow_le_pow_left₀ (expect_nonneg fun x _ => by split <;> norm_num) h _
  rw [show E.card = (Fintype.card J).choose n by simp [E],← Nat.cast_pow]
  exact Nat.cast_le.mpr (Nat.choose_le_pow _ _)

open Real

omit [Fintype G] in
theorem reject_prob (hr : 100 ≤ (r:ℝ)) (g : Ω → G)
    (h : ∀ b, prob (fun x => g x = b) ≤ 1 / (r:ℝ)^(k+k+26)) :
    prob (reject r k g) ≤ exp (-2*(r:ℝ)) := by
  have hr' : 1 ≤ (r:ℝ) := by linarith
  have hi : prob (rare k g (I:=Fin r)) ≤ 1 / (r:ℝ)^26 := by
    refine (irregular_prob g (k:=k) (I:=Fin r) (by positivity) h).trans_eq ?_
    rw [Fintype.card_fin,pow_add,pow_add]
    field_simp
  refine (many_rare (J := Fin (r^24)) _ (by positivity) hi (r^23)).trans ?_
  have he : (Fintype.card (Fin (r^24)):ℝ) * (1/(r:ℝ)^26) ≤ exp (-2) := by
    rw [Fintype.card_fin,Nat.cast_pow,exp_neg,show (2:ℝ) = ((2:ℕ):ℝ)*1 by norm_num,
      exp_nat_mul,← one_div]
    have h₁ : exp 1 ≤ r := by linarith [exp_one_lt_d9]
    refine le_trans ?_ (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀
      (exp_pos _).le h₁ 2))
    apply le_of_eq
    field_simp
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [← exp_nat_mul,exp_le_exp,Nat.cast_pow]
  have h' := le_self_pow₀ hr' (show 23 ≠ 0 by decide)
  linarith

omit [Fintype Ω] [Nonempty Ω] in
theorem project_good {E : Type*} [Fintype E] [DecidableEq E] (k : ℕ)
    {θ : ℝ} (hθ : 0 < θ) (g : E → Ω → G) (x : Batch r Ω)
    (hgood : ∀ e, ¬reject r k (g e) x)
    (hsize : collisionCost k / (r:ℝ)^k ≤ θ^(2*k) * (1/(r:ℝ)^8001))
    (hE : (Fintype.card E:ℝ) ≤ (r:ℝ)) (c : G) :
    ‖Matrix.diagonal (fun v : Stage E r =>
      ((if c = locate (sample g x) v then (1:ℝ) else 0):ℂ)) *
        project E r k θ‖^2 ≤ 1/(r:ℝ)^8000 := by
  have hc := synth_class (k:=k) hθ (by positivity : 0 ≤ 1/(r:ℝ)^8001)
    (step (r^100)) (sample g x) (fun e a ha =>
      (regular_sampled (g e) x a (hgood e) ha).trans hsize)
    (fun e => locate_travels k (sample g x) e) c
  refine hc.trans ((mul_le_mul_of_nonneg_right hE (by positivity)).trans_eq ?_)
  rw [show (r:ℝ)^8001 = (r:ℝ)^8000 * (r:ℝ) by rw [pow_succ]]
  field_simp

lemma count_budget {E : Type*} [Fintype E] [DecidableEq E] (hr : 100 ≤ (r:ℝ))
    (hE : (Fintype.card E:ℝ) ≤ 36) :
    Real.log (Fintype.card (Stage E r):ℝ) ≤ (r:ℝ)^40 := by
  have hr' : 1 ≤ (r:ℝ) := by linarith
  have he : (Fintype.card (E × SampleIndex r):ℝ) ≤ (r:ℝ)^26 := by
    simp only [SampleIndex,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right (by linarith :
      (Fintype.card E:ℝ) ≤ (r:ℝ)) (by positivity)).trans_eq (by ring)
  change Real.log (Fintype.card ((E × SampleIndex r) → ZMod (r^100)):ℝ) ≤ _
  rw [Fintype.card_fun,ZMod.card,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow]
  rw [Nat.cast_ofNat]
  refine (mul_le_mul he (mul_le_mul hr (log_le_self (by positivity)) (log_nonneg hr')
    (by positivity)) (by positivity) (by positivity)).trans ?_
  rw [← sq,← pow_add]
  exact pow_le_pow_right₀ hr' (by decide)

theorem collision_budget {θ T : ℝ} (hT : 1 ≤ T)
    (hc : collisionCost 20000 ≤ T) (ht : 1 ≤ θ^10*T) :
    collisionCost 20000/T^20000 ≤ θ^(2*20000) * (1/T^8001) := by
  have h : 1 / T ≤ θ^10 := (div_le_iff₀ (by positivity)).mpr ht
  rw [show 2*20000 = 10*4000 by decide,pow_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by positivity) h 4000) (by positivity))
  rw [div_pow,one_pow,div_mul_div_comm,one_mul,← pow_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hT (by decide)


lemma choose_small (p : Ω → Prop) (f : Ω → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hp : prob p ≤ 1/4) {v : ℝ} (h : (𝔼 t, f t) ≤ v) :
    ∃ t, ¬ p t ∧ f t ≤ 2*v := by
  have hv : 0 ≤ v := (expect_nonneg (s := univ) fun t _ => hf t).trans h
  have ht : ∃ t, ¬p t := by
    by_contra! hh
    simp [prob,hh] at hp
    linarith
  obtain ⟨t₀,ht₀⟩ := ht
  by_contra! hh
  let b (t : Ω) := if p t then (1:ℝ) else 0
  have hu (t : Ω) (_ : t ∈ univ) : 2*v ≤ f t + (2*v)*b t := by
    by_cases ht : p t
    · simp [b,ht,hf]
    simp only [b,ite_eq_right ht,mul_zero,add_zero]
    exact (hh t ht).le
  have hx := lt_expect hu ⟨t₀,mem_univ _,by simpa [b,ht₀] using hh t₀ ht₀⟩
  rw [expect_add_distrib,← mul_expect] at hx
  change (𝔼 t, b t) ≤ 1/4 at hp
  nlinarith

theorem choose_batch {E Γ P : Type*} [Fintype E] [DecidableEq E]
    [Fintype Γ] [AddCommGroup Γ] (U : E → Ω → Γ) (f : Γ → ℂ) (A : Finset P)
    (F : P → Type*) [∀ p, AddCommGroup (F p)] (g : ∀ p, E → Ω → F p)
    {θ : ℝ} (hr : 20000 ≤ (r:ℝ)) (hE : (Fintype.card E:ℝ) ≤ 36)
    (hθ : 1/(r:ℝ) ≤ θ) (hf : ∀ χ, fiberFourier f χ ≠ 0 →
      ∃ e, 2*θ ≤ ‖fiberMultiplier (U e) χ‖)
    (hA : (A.card:ℝ)*Fintype.card E ≤ exp r)
    (hg : ∀ p ∈ A, ∀ e b, prob (fun x => g p e x = b) ≤ 1/(r:ℝ)^40026) :
    ∃ x : Batch r Ω, (∀ p ∈ A, ∀ e, ¬reject r 20000 (g p e) x) ∧
      leakage f (project E r 20000 θ) (move U x) ≤
        2/(r:ℝ)^20 * ∑ t, ‖f t‖^2 := by
  let p (x : Batch r Ω) := ∃ a ∈ A, ∃ e, reject r 20000 (g a e) x
  have hr' : 100 ≤ (r:ℝ) := by linarith
  have hp : prob p ≤ 1/4 := by
    refine (prob_union (A ×ˢ (univ : Finset E))
      (fun i => reject r 20000 (g i.1 i.2)) (q := p) ?_
      (r := exp (-2*(r:ℝ))) ?_).trans ?_
    · rintro x ⟨a,ha,e,he⟩
      exact ⟨(a,e),mem_product.mpr ⟨ha,mem_univ _⟩,he⟩
    · exact fun i hi => reject_prob hr' _ (hg _ (mem_product.mp hi).1 _)
    rw [card_product,card_univ,Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right hA (exp_pos _).le).trans ?_
    rw [← exp_add,show (r:ℝ)+ -2*(r:ℝ) = -(r:ℝ) by ring,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (r:ℝ)])
  obtain ⟨x,hx,he⟩ := choose_small p (fun x => leakage f (project E r 20000 θ) (move U x))
    (fun _ => sum_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _) hp
    (leakage_sample U f hr' (by exact_mod_cast hr) hE hθ hf)
  refine ⟨x,fun a ha e hh => hx ⟨a,ha,e,hh⟩,he.trans_eq ?_⟩
  ring

end Window
end
end Seven
end

-- WindowTransfer
section
open Filter Finset NumberField CMGold
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace Seven
noncomputable section
namespace Window

variable {P Ω V : Type*} [DecidableEq P]
    {F : P → Type*} [∀ p,Fintype (F p)] [∀ p, Nonempty (F p)]
    {S : Finset Ω} {w : Ω → ℝ} {a : Ω → ∀ p, F p}
    {J W A : Finset P} {ε : ℝ} {k n : ℕ}

lemma avoid_uniform [Fintype P] (J : Finset P) (R : ∀ p, Finset (F p)) :
    (𝔼 x : (∀ p, F p), avoids J R id x) = noHitMass F R J := by
  let u (p : P) (x : F p) := if p ∈ J then 1 - (if x ∈ R p then (1:ℝ) else 0) else 1
  have h₁ (x : ∀ p, F p) : avoids J R id x = ∏ p, u p (x p) := by
    unfold u
    rw [← prod_filter,filter_mem_eq_inter,univ_inter]
    rfl
  have h₂ (p : P) : (∑ x, u p x) / (Fintype.card (F p):ℝ) =
      if p ∈ J then 1 - ((R p).card:ℝ)/Fintype.card (F p) else 1 := by
    have h₀ : (Fintype.card (F p):ℝ) ≠ 0 := by positivity
    by_cases hp : p ∈ J
    · simp only [u,ite_eq_left hp,sum_sub_distrib,← sum_filter,
        filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,card_univ,mul_one,
        sub_div,div_self h₀]
    simp [u,hp,h₀]
  simp only [h₁,Fintype.expect_eq_sum_div_card,← Fintype.prod_sum,
    Fintype.card_pi,Nat.cast_prod,← prod_div_distrib]
  simp_rw [h₂]
  rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  rfl

def transferCost (n k : ℕ) (ε : ℝ) (F : P → Type*) [∀ p, Fintype (F p)]
    (J : Finset P) :=
  (ε + 1/(2:ℝ)^k) * Real.exp ((2*n:ℝ) * ∑ p ∈ J, 1/(Fintype.card (F p):ℝ))

set_option maxHeartbeats 500000 in
lemma avoid_error [Fintype P] (hε : 0 ≤ ε) (hw : ∀ x ∈ S, 0 ≤ w x)
    (h : ∀ d ⊆ J, d.card ≤ k → CRTApprox S w F a d ε)
    (R : ∀ p, Finset (F p)) (hn : ∀ p ∈ J, (R p).card ≤ n) :
    |(∑ x ∈ S, w x * avoids J R a x) - (𝔼 x : (∀ p, F p), avoids J R id x)| ≤
      transferCost n k ε F J := by
  have he := CRTApprox.nohit (a := a) (F := F) (J := J) (T := ∅) (k := k) hε hw (disjoint_empty_left _)
    (fun d hd hk => by
      letI : DecidableEq P := Classical.typeDecidableEq P
      rw [empty_union]
      exact h d hd hk) (fun p => Classical.arbitrary (F p)) R
  simp only [notMem_empty,IsEmpty.forall_iff,implies_true,ite_true,mul_one,prod_empty,
    one_mul] at he
  rw [avoid_uniform]
  refine he.trans ?_
  rw [transferCost,noHitCost,mul_sum,Real.exp_sum]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => by positivity) ?_) (by positivity)
  intro p hp
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [add_comm,← mul_div_assoc,← mul_div_assoc,mul_one]
  exact add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hn p hp)) (by norm_num))
    (by positivity)) _

def selAvoid (J : Finset P) (a : Ω → ∀ p,F p) (y : V → ∀ p,F p)
    (x : Ω) (v : V) : ℝ :=
  ∏ p ∈ J, (1 - if a x p = y v p then (1:ℝ) else 0)

def survive (F : P → Type*) [∀ p, Fintype (F p)] (A : Finset P) : ℝ :=
  ∏ p ∈ A, (1 - 1/(Fintype.card (F p):ℝ))

def localWeight (W A : Finset P) (a : Ω → ∀ p,F p) (y : V → ∀ p,F p)
    (x : Ω) (v : V) : ℝ :=
  selAvoid W a y x v * (selAvoid A a y x v - survive F A)

omit [DecidableEq P] in
lemma survive_bounds (F : P → Type*) [∀ p, Fintype (F p)] [∀ p, Nonempty (F p)]
    (A : Finset P) : survive F A ∈ Set.Icc (0:ℝ) 1 := by
  have h (i : P) : 0 ≤ 1 - 1/(Fintype.card (F i):ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr Fintype.card_pos) (by positivity))
  exact ⟨prod_nonneg fun i _ => h i,prod_le_one₀ (fun i _ => h i)
    (fun i _ => sub_le_self _ (by positivity))⟩

def targets (W : Finset P) (y : V → ∀ p,F p) (f : Fin n → V)
    (s : Finset (Fin n)) (p : P) :=
  (if p ∈ W then univ else s).image (fun i => y (f i) p)

omit [∀ p,Fintype (F p)] [∀ p, Nonempty (F p)] in
lemma target_card (W : Finset P) (y : V → ∀ p,F p) (f : Fin n → V)
    (s : Finset (Fin n)) (p : P) : (targets W y f s p).card ≤ n :=
  card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin n))

omit [DecidableEq P] [∀ p,Fintype (F p)] [∀ p, Nonempty (F p)] in
lemma avoid_one (x : Ω) (p : P) (y : V → ∀ p, F p) (f : Fin n → V)
    (s : Finset (Fin n)) :
    (∏ i ∈ s, (1 - if a x p = y (f i) p then (1:ℝ) else 0)) =
      1 - if a x p ∈ s.image (fun i => y (f i) p) then (1:ℝ) else 0 := by
  split
  · rename_i h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    rw [prod_eq_zero hi (by rw [ite_eq_left he.symm,sub_self]),sub_self]
  rename_i h
  rw [sub_zero]
  refine prod_eq_one fun i hi => ?_
  simp [show a x p ≠ y (f i) p from fun he => h (mem_image.mpr ⟨i,hi,he.symm⟩)]

omit [∀ p, Nonempty (F p)] in
lemma expand_local (hd : Disjoint W A) (a : Ω → ∀ p,F p) (x : Ω)
    (y : V → ∀ p,F p) (f : Fin n → V) :
    (∏ i, localWeight W A a y x (f i)) =
      ∑ s ∈ (univ : Finset (Fin n)).powerset,
        avoids (W ∪ A) (targets W y f s) a x * ∏ _i ∈ univ \ s, -survive F A := by
  simp only [localWeight,prod_mul_distrib,sub_eq_add_neg]
  rw [prod_add,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_assoc]
  congr 1
  unfold avoids selAvoid
  rw [prod_union hd,Finset.prod_comm (s := (univ : Finset (Fin n))) (t := W),
    Finset.prod_comm (s := s) (t := A)]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    unfold targets
    rw [ite_eq_left hp]
    exact avoid_one x p y f univ
  refine prod_congr rfl fun p hp => ?_
  unfold targets
  rw [ite_eq_right (show p ∉ W from fun hp' => disjoint_left.mp hd hp' hp)]
  exact avoid_one x p y f s

theorem local_error [Fintype P] (hd : Disjoint W A) (hε : 0 ≤ ε) (hw : ∀ x ∈ S, 0 ≤ w x)
    (h : ∀ d ⊆ W ∪ A, d.card ≤ k → CRTApprox S w F a d ε)
    (y : V → ∀ p,F p) (f : Fin n → V) :
    |(∑ x ∈ S, w x * ∏ i, localWeight W A a y x (f i)) -
      (𝔼 x : (∀ p,F p), ∏ i, localWeight W A id y x (f i))| ≤
      2^n * transferCost n k ε F (W ∪ A) := by
  let c (s : Finset (Fin n)) := ∏ _i ∈ univ \ s, -survive F A
  have hc (s) : |c s| ≤ 1 := by
    unfold c
    rw [abs_prod]
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => ?_)
    rw [abs_neg,abs_of_nonneg (survive_bounds F A).1]
    exact (survive_bounds F A).2
  simp only [expand_local hd,mul_sum]
  rw [sum_comm,expect_sum_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hz : (2:ℝ)^n * transferCost n k ε F (W ∪ A) =
      ∑ _s ∈ (univ : Finset (Fin n)).powerset, transferCost n k ε F (W ∪ A) := by
    rw [sum_const,nsmul_eq_mul,card_powerset,card_univ,Fintype.card_fin,
      Nat.cast_pow,Nat.cast_ofNat]
  rw [hz]
  refine sum_le_sum fun s _ => ?_
  simp only [← mul_assoc,← sum_mul,← expect_mul,← sub_mul,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hc s)).trans ?_
  exact avoid_error hε hw h (targets W y f s) (fun p _ => target_card W y f s p)

end Window
end
end Seven
end

-- WindowPull
section
open Finset Matrix CMGold NumberField
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace Seven
noncomputable section
namespace Window

variable {P Ω V : Type*} [DecidableEq P]
    {F : P → Type*} [∀ p,Fintype (F p)] [∀ p, Nonempty (F p)]
    {S : Finset Ω} {w : Ω → ℝ} {a : Ω → ∀ p,F p}
    {J W A : Finset P} {ε : ℝ} {k n : ℕ}

def part (J U : Finset P) := univ.filter (fun p : J => p.val ∈ U)

lemma part_mem (J U : Finset P) (p : J) : p ∈ part J U ↔ p.val ∈ U := by
  simp [part]

lemma parts_disjoint (hd : Disjoint W A) :
    Disjoint (part J W) (part J A) := by
  refine disjoint_left.mpr fun p hp hq =>
    disjoint_left.mp hd ((part_mem _ _ _).mp hp) ((part_mem _ _ _).mp hq)

lemma parts_univ (W A : Finset P) :
    part (W ∪ A) W ∪ part (W ∪ A) A = univ := by
  ext p
  rw [mem_union,part_mem,part_mem,← mem_union]
  exact iff_of_true p.property (mem_univ _)

lemma part_prod (f : P → ℝ) (h : W ⊆ J) :
    ∏ p ∈ part J W, f p.val = ∏ p ∈ W, f p := by
  refine prod_bij (fun p _ => p.val) (fun p hp => (part_mem _ _ p).mp hp)
    (fun _ _ _ _ => Subtype.ext) (fun p hp => ⟨⟨p,h hp⟩,(part_mem _ _ _).mpr hp,rfl⟩)
    (fun _ _ => rfl)

def pull (F : P → Type*) (J : Finset P) (a : Ω → ∀ p,F p) (x : Ω) (p : J) :=
  a x p.val

omit [∀ p,Nonempty (F p)] in
lemma part_weight (hd : W ⊆ J) (he : A ⊆ J) (y : V → ∀ p,F p)
    (x : Ω) (v : V) :
    localWeight (part J W) (part J A) (pull F J a) (pull F J y) x v =
      localWeight W A a y x v := by
  unfold localWeight selAvoid survive
  exact congrArg₂ (· * ·) (part_prod (fun p => 1 - if a x p = y v p then (1:ℝ) else 0) hd)
    (congrArg₂ (· - ·) (part_prod (fun p => 1 - if a x p = y v p then (1:ℝ) else 0) he)
    (part_prod (fun p => 1 - 1 / (Fintype.card (F p):ℝ)) he))

lemma crt_pull (T : Finset (↑J))
    (h : CRTApprox S w F a (T.image Subtype.val) ε) :
    CRTApprox S w (fun p : J => F p.val) (pull F J a) T ε := by
  intro y
  let y' (p : P) := if h : p ∈ J then y ⟨p,h⟩ else Classical.arbitrary (F p)
  have hh (x : Ω) : (∀ p ∈ T.image Subtype.val, a x p = y' p) ↔
      (∀ p ∈ T, pull F J a x p = y p) := by
    constructor
    · intro hh p hp
      have he : y' p.val = y p := dite_eq_left p.property
      exact (hh _ (mem_image.mpr ⟨p,hp,rfl⟩)).trans he
    intro hh p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have he : y' q.val = y q := dite_eq_left q.property
    exact (hh q hq).trans he.symm
  have he := h y'
  rw [prod_image Subtype.val_injective.injOn] at he
  simp only [hh] at he
  convert he using 7
  all_goals congr!

theorem pull_error (hd : Disjoint W A) (hε : 0 ≤ ε) (hw : ∀ x ∈ S, 0 ≤ w x)
    (h : ∀ d ⊆ W ∪ A, d.card ≤ k → CRTApprox S w F a d ε)
    (y : V → ∀ p,F p) (f : Fin n → V) :
    |(∑ x ∈ S, w x * ∏ i, localWeight W A a y x (f i)) -
      (𝔼 x : (∀ p : (↑(W ∪ A)), F p.val), ∏ i, localWeight (part (W ∪ A) W)
        (part (W ∪ A) A) id (pull F (W ∪ A) y) x (f i))| ≤
      2^n * transferCost n k ε F (W ∪ A) := by
  have hc (d : Finset (↑(W ∪ A))) (_ : d ⊆ part (W ∪ A) W ∪ part (W ∪ A) A)
      (hk : d.card ≤ k) :
      CRTApprox S w (fun p : (↑(W ∪ A)) => F p.val) (pull F (W ∪ A) a) d ε := by
    refine crt_pull d (h _ ?_ (card_image_le.trans hk))
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact q.property
  have he := local_error (parts_disjoint hd) hε hw hc (pull F (W ∪ A) y) f
  have hsum := Finset.sum_finset_coe (fun p => 1 / (Fintype.card (F p):ℝ)) (W ∪ A)
  simp only [part_weight subset_union_left subset_union_right,parts_univ,transferCost] at he
  unfold transferCost
  rw [← hsum]
  exact he

variable [Fintype V] [DecidableEq V]

theorem pull_trace (n : ℕ) (hn : 0 < n) (C : Matrix V V ℂ) (hC : ‖C‖ ≤ 1)
    (hd : Disjoint W A) (hε : 0 ≤ ε) (hw : ∀ x ∈ S, 0 ≤ w x)
    (h : ∀ d ⊆ W ∪ A, d.card ≤ k → CRTApprox S w F a d ε)
    (y : V → ∀ p,F p) :
    (∑ x ∈ S, w x * (trace ((Cᴴ * diagonal (fun v =>
      (localWeight W A a y x v:ℂ)) * C)^n)).re) ≤
      (𝔼 x : (∀ p : (↑(W ∪ A)), F p.val), (trace ((Cᴴ * diagonal
        (fun v => (localWeight (part (W ∪ A) W) (part (W ∪ A) A) id
          (pull F (W ∪ A) y) x v:ℂ)) * C)^n)).re) +
      (Fintype.card V:ℝ)^n * (2^n * transferCost n k ε F (W ∪ A)) :=
  trace_compare n hn C hC S w _ _ (by unfold transferCost; positivity)
    (pull_error hd hε hw h y)

end Window
end
end Seven
end

