import Conjectures.Goldbach.Ogp14SecondUnion14.Chebotarev
import Conjectures.Goldbach.Ogp14SecondUnion14.Density

open OAI.NumberTheory.Transcendence Arith.Prime.PIT Finset FiniteLevel Filter Topology
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {pts : Points} {params : Finset ℤ} {start : ℕ}

def dropEvent (pts : Points) (params : Finset ℤ) (start idx : ℕ) (param : ℤ) (prime : ℕ) :=
  joint pts params start prime ∧ pass (W := model) (packet pts param) idx prime ∧
    ¬ pass (W := model) (packet pts param) (idx+1) prime

def LossBound (pts : Points) (params : Finset ℤ) (start : ℕ) (mass : ℝ) :=
  ∀ idx : ℕ, start ≤ idx → ∀ param ∈ params, ∃ (pred : ℕ → Prop) (val : ℝ),
    Tendsto (ratio pred) atTop (𝓝 val) ∧ val ≤ mass / multiplicity idx ∧
      ∀ prime : Nat.Primes, dropEvent pts params start idx param prime.val → pred prime.val

def InitialBlock (pts : Points) (params : Finset ℤ) : Prop :=
  ∃ (start : ℕ) (grp : Type) (_ : Group grp) (_ : Fintype grp)
    (old : GQ →* grp) (test : grp → Prop),
    params.card < start ∧ Function.Surjective old ∧ IsLocallyConstant old ∧
    ClassTest test ∧ (∃ elem, test elem) ∧
    (∀ᶠ prime : Nat.Primes in cofinite, joint pts params start prime.val ↔ test (old (Cyclic.F prime))) ∧
    ∀ idx : ℕ, start ≤ idx → ∀ [Fact (idx+1).Prime], ∀ param ∈ params,
      ∃ quot : GQ →* Aff (idx+1), Function.Surjective (old.prod quot) ∧ IsLocallyConstant quot ∧
        ∀ᶠ prime : Nat.Primes in cofinite, dropEvent pts params start idx param prime.val →
          obstructed (quot (Cyclic.F prime))

lemma affine_loss_bound (block : InitialBlock pts params) :
    ∃ (start : ℕ) (mass : ℝ), params.card < start ∧ 0 < mass ∧
      Tendsto (ratio (joint pts params start)) atTop (𝓝 mass) ∧ LossBound pts params start mass := by
  obtain ⟨start,grp,_,_,old,test,large,sur,lc,stable,⟨elem,mem⟩,agree,layers⟩ := block
  have pos : 0 < proportion test := by
    have nonempty : 0 < (univ.filter test).card := card_pos.mpr ⟨elem,mem_filter.mpr ⟨mem_univ _,mem⟩⟩
    unfold proportion
    positivity
  refine ⟨start,proportion test,large,pos,cyclic_density old sur lc stable _ agree,?_⟩
  intro idx hidx param hm
  have low : 0 < idx := by omega
  have nonneg : 0 < multiplicity idx := by unfold multiplicity; positivity
  by_cases hp : (idx+1).Prime
  · let _ : Fact (idx+1).Prime := ⟨hp⟩
    obtain ⟨quot,onto,localConst,frob⟩ := layers idx hidx param hm
    let pred := fun num : ℕ => dropEvent pts params start idx param num ∨
      ∃ prime : Nat.Primes, prime.val = num ∧ meetTest test (idx+1) ((old.prod quot) (Cyclic.F prime))
    refine ⟨pred,proportion (meetTest test (idx+1)),cyclic_density (old.prod quot) onto
      (lc.prodMk localConst) (meet_stable stable) pred ?_,?_,?_⟩
    · filter_upwards [agree,frob] with prime hg hf
      refine ⟨?_,fun passed => Or.inr ⟨prime,rfl,passed⟩⟩
      rintro (event | ⟨other,eq,passed⟩)
      · exact ⟨hg.mp event.1,hf event⟩
      · rwa [← Subtype.ext eq]
    · rw [meet_proportion,le_div_iff₀ nonneg,mul_assoc]
      refine mul_le_of_le_one_right pos.le ?_
      have bound := obstruction_proportion (ell := idx+1)
      rw [Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at bound
      exact bound
    · exact fun _ event => Or.inl event
  · refine ⟨fun _ => False,0,?_,by positivity,?_⟩
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun bound => ?_)
      simp [ratio]
    · intro prime event
      obtain ⟨_,⟨hq,disc,points,red,tests⟩,fail⟩ := event
      exact fail ⟨hq,disc,points,red,fun ell he le => tests ell he
        (by have ne : ell ≠ idx+1 := fun eq => hp (eq ▸ he); omega)⟩

lemma joint_step {mass : ℝ} (loss : LossBound pts params start mass)
    (density : ℕ → ℝ) (fixed : ∀ level, Tendsto (ratio (joint pts params level)) atTop (𝓝 (density level)))
    (idx : ℕ) (above : start ≤ idx) :
    density idx - density (idx+1) ≤ (params.card : ℝ) * mass / multiplicity idx := by
  choose pred val good using fun param : params => loss idx above param.val param.property
  have limits := tendsto_finsetSum (f := fun param : params => ratio (pred param)) (a := val) univ
    (fun param _ => (good param).1)
  have le : density idx ≤ density (idx+1) + ∑ param, val param := by
    refine le_of_tendsto_of_tendsto (fixed idx) ((fixed (idx+1)).add limits) ?_
    refine Eventually.of_forall fun bound => ?_
    let pool := primesTo bound
    let rejected := fun param : params => pool.filter (pred param)
    have sub : pool.filter (joint pts params idx) ⊆
        pool.filter (joint pts params (idx+1)) ∪ univ.biUnion rejected := by
      intro prime mem
      obtain ⟨inSet,passed⟩ := mem_filter.mp mem
      by_cases next : joint pts params (idx+1) prime
      · exact mem_union_left _ (mem_filter.mpr ⟨inSet,next⟩)
      unfold joint at next
      push Not at next
      obtain ⟨param,hm,fail⟩ := next
      let member : params := ⟨param,hm⟩
      refine mem_union_right _ (mem_biUnion.mpr ⟨member,mem_univ _,mem_filter.mpr ⟨inSet,?_⟩⟩)
      exact (good member).2.2 ⟨prime,(mem_filter.mp inSet).2⟩
        ⟨fun other ho => nested _ _ _ above prime (passed other ho),passed param hm,fail⟩
    have card := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    change ratio _ bound ≤ ratio _ bound + ∑ param : params, ratio (pred param) bound
    simp only [ratio,← sum_div,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card) (by positivity)
  rw [sub_le_iff_le_add',mul_div_assoc]
  refine le.trans (add_le_add_right ?_ _)
  calc
    _ ≤ ∑ _param : params, mass / multiplicity idx := sum_le_sum fun param _ => (good param).2.1
    _ = _ := by rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]

theorem positive_of_block (block : InitialBlock pts params) : admissible pts params := by
  obtain ⟨start,mass,large,pos,base,loss⟩ := affine_loss_bound block
  intro density fixed tends
  have first := tendsto_nhds_unique (fixed start) base
  have low : 0 < start := by omega
  have tiny : (params.card : ℝ) * mass / start < mass := by
    rw [div_lt_iff₀ (by positivity),mul_comm mass]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast large) pos
  have lower : ∀ᶠ level in atTop, mass - (params.card : ℝ) * mass / start ≤ density level := by
    filter_upwards [eventually_ge_atTop start] with level high
    have total := sum_le_sum (s := Ico start level) fun idx mem =>
      joint_step loss density fixed idx (mem_Ico.mp mem).1
    rw [reciprocal_sum low high] at total
    have tel := sum_Ico_sub (fun idx => -density idx) high
    simp only [neg_sub_neg] at tel
    rw [tel,first] at total
    linarith [show 0 ≤ (params.card : ℝ) * mass / level by positivity]
  exact (sub_pos.mpr tiny).not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds tends lower)

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
