import Conjectures.Erdos.P813.Group03

section
/- The legal supplementary law.  Both the no-supplement frame and the
   supplemented frame are mixed, which allows the pass estimate without
   revealing the current supplement when conditioning on the other one. -/

namespace PL567
open Finset Filter
open scoped Classical
noncomputable section

namespace Scale
variable {q : ℕ}

lemma enough_room (hq : 10^12 ≤ q) : 2*100^2*((q^2+2)*M q) ≤ h q := by
  have hi : 2 ≤ q^2 := le_trans (show 2 ≤ q by omega) (le_self_pow₀ (by omega) (by decide))
  apply le_trans _ (rare_floor hq)
  have hu : q^2+2 ≤ 2*q^2 := by omega
  calc
    _ ≤ 2*100^2*(2*q^2*M q) := by gcongr
    _ = 40000*(q^2*M q) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

lemma supp_room (hq : 10^12 ≤ q) : (R₀:ℝ)*suppCap q ≤ (h q:ℝ) := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have he : (2:ℝ)*R₀ ≤ (q:ℝ)^10 := by
    have hq' : (10:ℝ)^12 ≤ q := by exact_mod_cast hq
    exact le_trans (by norm_num [R₀];linarith) (le_self_pow₀ (by linarith) (by decide))
  have h1 : (1:ℝ) ≤ h q := by exact_mod_cast h_pos (by omega : 64 ≤ q)
  have hf : (t q:ℝ) / (q:ℝ)^5 < (h q:ℝ) + 1 := Nat.lt_floor_add_one _
  have ht : (t q:ℝ)/(q:ℝ)^5 ≤ 2*h q := by linarith only [h1,hf]
  rw [suppCap, show 15=5+10 by rfl, pow_add,← div_div,← mul_div_assoc]
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) R₀),
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) (h q))]

lemma supp_tail (hq : 10^12 ≤ q) :
    (N q:ℝ) * Real.exp (-(suppCap q)/2) ≤ 1/100 := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hq' : 64 ≤ q := by omega
  have hc : (q:ℝ) ≤ suppCap q := by
    rw [suppCap,le_div_iff₀ (by positivity), ← pow_succ',← Real.rpow_natCast]
    exact le_trans (monotone_pow hq' (by norm_num [eta] : (↑(15+1:ℕ):ℝ) ≤ 336-eta)) (x_le q)
  have hn : (1:ℝ) ≤ N q := by
    rw [N_eq,Nat.cast_pow]
    exact one_le_pow₀ (by exact_mod_cast (show 1≤q by omega))
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<100)).mpr
  rw [one_mul,mul_comm _ (100:ℝ)]
  exact le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hn (by decide : (2:ℕ)≠0))
    (by norm_num)) ((exp_large hq).trans (Real.exp_le_exp.mpr (by linarith only [hc,hp])))
end Scale

namespace Frame
variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U]
  {p : Frame U V} {q : ℕ} {z : Finset (Sym2 U)}

def Legal (p : Frame U V) (q : ℕ) (z : Finset (Sym2 U)) : Prop :=
  avoid p.forbid z ∧
  (∀ x, ((univ.filter ((p.B z).Adj x)).card:ℝ) ≤ Scale.suppCap q) ∧
  ¬ Crowd (p.Fan (p.B z)) K₁ K₂

omit [Fintype V] in
lemma Legal.supp (h : p.Legal q z) : Supplement p.J (p.B z) := supplement h.1

lemma Profile.legal_cost (hp : p.Profile q) (hq : 10^12 ≤ q)
    (hu : Fintype.card U = Scale.N q) (hb : 1000 * supConst K₁ K₂ ≤ (q:ℝ)) :
    cond p.trials (fun _ => Scale.supp q) p.forbid (fun z => ¬ p.Legal q z) ≤ 1/2 := by
  let F := p.forbid
  let A := fun (x : U) (z : Finset (Sym2 U)) =>
    Scale.suppCap q ≤ ((univ.filter ((p.B z).Adj x)).card:ℝ)
  let C := fun z => Crowd (p.Fan (p.B z)) K₁ K₂
  let w : Sym2 U → ℝ := fun _ => Scale.supp q
  have h64 : 64 ≤ q := by omega
  have hv : Valid w := Scale.supp_valid h64
  have ha : cond p.trials w F (fun z => ∃ x ∈ univ, A x z) ≤ 1/100 := by
    apply le_trans (cond_union hv p.trials F univ A)
    refine le_trans (sum_le_sum fun x _ => hp.supp_degree h64 x) ?_
    rw [sum_const,nsmul_eq_mul,card_univ,hu]
    exact Scale.supp_tail hq
  have hc : cond p.trials w F C ≤ 1/1000 := hp.paid h64 hu hb
  have hs := (hp.supp_budget h64).small hv ((Scale.xi_small h64).trans (by norm_num))
  let M := Law.given p.trials w F hv hs
  let D := fun z => ∃ x ∈ univ, A x z
  have hE : cond p.trials w F (fun z => D z ∨ C z) ≤
      cond p.trials w F D + cond p.trials w F C := by
    simpa only [M,Law.P_given] using M.P_or D C
  refine le_trans ?_ (hE.trans ((add_le_add ha hc).trans (by norm_num)))
  unfold cond
  apply div_le_div_of_nonneg_right _ (pr_nn hv _ _)
  refine pr_mono hv ?_
  intro z _ hz
  refine ⟨?_,hz.2⟩
  by_cases he : C z
  · exact Or.inr he
  left
  by_contra hd
  exact hz.1 ⟨hz.2,fun x => le_of_not_ge (fun h => hd ⟨x,mem_univ _,h⟩),he⟩

omit [DecidableEq U] in
lemma Profile.base_mix (hp : p.Profile q) (hq : 10^12 ≤ q)
    (hf : ¬Crowd (Fork p.P) K₁ K₂) : p.Mixed ⊥ (Scale.h q) := by
  refine mix hp (Scale.h_pos (by omega)) (Scale.enough_room hq) ?_ hf ?_
  · intro w
    simp
  · rintro ⟨f,g,_,_,e⟩
    obtain ⟨a,b,_,h⟩ := e ⟨0,by decide⟩
    rcases h with h|h|h
    · exact h.2
    · exact h.2
    · exact h.2

lemma Profile.legal_mix (hp : p.Profile q) (hq : 10^12 ≤ q)
    (hf : ¬Crowd (Fork p.P) K₁ K₂) (h : p.Legal q z) :
    p.Mixed (p.B z) (Scale.h q) ∧ Position.Sparse (p.Blocked (p.B z)) q := by
  refine ⟨mix hp (Scale.h_pos (by omega)) (Scale.enough_room hq) ?_ hf h.2.2,
    hp.blocked_degree (by omega) h.2.1⟩
  intro w
  have he := (mul_le_mul_of_nonneg_left (h.2.1 w) (Nat.cast_nonneg (α:=ℝ) R₀)).trans
    (Scale.supp_room hq)
  exact_mod_cast he

end Frame
end
end PL567
end

section
/- Laws supported on ready block families and legal supplements, §§3,5.
   Conditioning on each of the two extra events costs a factor at most two. -/
namespace PL567
open Scale Finset
open scoped Classical
noncomputable section

namespace RandomBlock
variable {S V : Type} [Fintype S] [Fintype V] {q D : ℕ}

def Ready (q D : ℕ) (t : Finset (S ↪ V)) : Prop :=
  Good q D t ∧ ¬ Crowd (Tie t) K₁ K₂

abbrev ReadySample (S V : Type) [Fintype S] [Fintype V] (q D : ℕ) :=
  {t : Finset (S ↪ V) // Ready q D t}

def prior (size : Size q D) (hS : Fintype.card S = q) (hV : Fintype.card V = n q) :
    Law (Finset (S ↪ V)) :=
  Law.given (trials S V) (prob S V q D) (bad S V) (size.rates hS hV).valid
    ((size.budget hS hV).small (size.rates hS hV).valid (size.fee32.trans (by norm_num)))

theorem P_prior (size : Size q D) (hS : Fintype.card S = q) (hV : Fintype.card V = n q)
    (F : Finset (S ↪ V) → Prop) :
    (prior size hS hV).P F = cond (trials S V) (prob S V q D) (bad S V) F :=
  Law.P_given ..

theorem prior_failure (size : Size q D) (hS : Fintype.card S = q)
    (hV : Fintype.card V = n q) (hε : eps q ≤ 1/1000) (hb : 1000 * blockConst K₁ K₂ ≤ (q:ℝ)) :
    (prior size hS hV).P (fun t => ¬Ready q D t) ≤ 1/2 := by
  let A := fun t : Finset (S ↪ V) => ¬Good q D t
  let B := fun t : Finset (S ↪ V) => Crowd (Tie t) K₁ K₂
  have inc (t : Finset (S ↪ V)) (u : ¬Ready q D t) : A t ∨ B t := by
    by_cases ht : Good q D t
    · exact .inr (Classical.byContradiction fun hc => u ⟨ht,hc⟩)
    exact .inl ht
  refine (Law.P_mono inc).trans (((prior size hS hV).P_or A B).trans ?_)
  rw [P_prior,P_prior]
  exact (add_le_add ((size.fail hS hV).trans hε) (size.paid hS hV hb)).trans (by norm_num)

def base (size : Size q D) (hS : Fintype.card S = q) (hV : Fintype.card V = n q)
    (hε : eps q ≤ 1/1000) (hb : 1000 * blockConst K₁ K₂ ≤ (q:ℝ)) :
    Law (ReadySample S V q D) :=
  (prior size hS hV).select (Ready q D) (prior_failure size hS hV hε hb)

theorem P_base (size : Size q D) (hS : Fintype.card S = q) (hV : Fintype.card V = n q)
    (hε : eps q ≤ 1/1000) (hb : 1000 * blockConst K₁ K₂ ≤ (q:ℝ)) (F : Finset (S ↪ V) → Prop) :
    (base size hS hV hε hb).P (fun t => F t.val) ≤
      2 * cond (trials S V) (prob S V q D) (bad S V) F := by
  rw [← P_prior size hS hV]
  exact (prior size hS hV).P_select _ (prior_failure size hS hV hε hb) F

end RandomBlock

namespace Frame
variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] {q : ℕ}

abbrev Extra (p : Frame U V) (q : ℕ) := {z : Finset (Sym2 U) // p.Legal q z}

variable (p : Frame U V)

def suppPrior (hp : p.Profile q) (hq : 10^12 ≤ q) : Law (Finset (Sym2 U)) :=
  Law.given p.trials (fun _ => supp q) p.forbid (supp_valid (by omega))
    ((hp.supp_budget (by omega)).small (supp_valid (by omega))
      ((xi_small (by omega)).trans (by norm_num)))

theorem P_suppPrior (hp : p.Profile q) (hq : 10^12 ≤ q) (F : Finset (Sym2 U) → Prop) :
    (p.suppPrior hp hq).P F = cond p.trials (fun _ => supp q) p.forbid F :=
  Law.P_given ..

theorem extra_failure (hp : p.Profile q) (hq : 10^12 ≤ q)
    (hu : Fintype.card U = N q) (hb : 1000 * supConst K₁ K₂ ≤ (q:ℝ)) :
    (p.suppPrior hp hq).P (fun z => ¬ p.Legal q z) ≤ 1/2 := by
  rw [P_suppPrior]
  exact hp.legal_cost hq hu hb

def extra (hp : p.Profile q) (hq : 10^12 ≤ q) (hu : Fintype.card U = N q)
    (hb : 1000 * supConst K₁ K₂ ≤ (q:ℝ)) : Law (p.Extra q) :=
  (p.suppPrior hp hq).select (p.Legal q) (p.extra_failure hp hq hu hb)

theorem P_extra (hp : p.Profile q) (hq : 10^12 ≤ q) (hu : Fintype.card U = N q)
    (hb : 1000 * supConst K₁ K₂ ≤ (q:ℝ)) (F : Finset (Sym2 U) → Prop) :
    (p.extra hp hq hu hb).P (fun z => F z.val) ≤
      2 * cond p.trials (fun _ => supp q) p.forbid F := by
  rw [← p.P_suppPrior hp hq]
  exact (p.suppPrior hp hq).P_select _ (p.extra_failure hp hq hu hb) F

end Frame
end
end PL567
end

section
/- P. Liu, Erdős 567, Lemma 6.2. Conditioning on the first acceptable
   block family and then on the simultaneous lift estimates costs at
   most two in each tail. The placement and blocking relation are fixed. -/
namespace PL567.Lift
open Finset Scale RandomBlock
open scoped Classical
noncomputable section

variable {S K V : Type} [Field K] [Fintype S] [Fintype K] [Fintype V]
  [Nonempty (S ≃ K)] {q D : ℕ}

abbrev GoodDraws (β : K) (G : SimpleGraph S) (W : ReadySample S V q D) :=
  {η : W.val → Draw S K // Stats β (fun i : W.val => i.val) (aug G) η q D}

theorem A_bound (β : K) (G : SimpleGraph S)
    (O : (V × Addr K) → (V × Addr K) → Prop) (σ : Equiv.Perm (V × Addr K))
    (size : Size q D) (hS : Fintype.card S = q) (hK : Fintype.card K = q)
    (hV : Fintype.card V = n q) (hd : ∀ u, D ≤ (univ.filter (G.Adj u)).card)
    (hε : eps q ≤ 1/1000) (hb : 1000 * blockConst K₁ K₂ ≤ (q:ℝ))
    (second : ∀ W : ReadySample S V q D, Law (GoodDraws β G W))
    (hsecond : ∀ (W : ReadySample S V q D) (F : (W.val → Draw S K) → Prop), (second W).P (fun η => F η.val) ≤
      2 * (Law.pi fun _ : W.val => random S K q (by have := size.seed; omega)).P F)
    (refl : ∀ x, O x x) (sym : ∀ ⦃x y⦄, O x y → O y x)
    (thin : Position.Thin Prod.fst O q σ)
    (small : (N q:ℝ)^(t q) * (Real.exp (-(Position.u q * d q)/(64*(n q:ℝ))) +
      Real.exp (-(Position.u q * d q)/(8*(n q:ℝ)) * Position.hit q)) ≤ 1/100) :
    ((base size hS hV hε hb).bind second).P (fun i =>
      ∃ T : Finset (V × Addr K), T.card ≤ t q ∧ Set.InjOn Prod.fst (T : Set (V × Addr K)) ∧
        (∀ x ∈ T, ∀ y ∈ T, ¬ (Copies (atlas β (fun j : i.1.val => j.val) i.2.val) G
          (fun k => allowed i.2.val k ∧ Keep (atlas β (fun j : i.1.val => j.val) i.2.val)
            (fun x y => O (σ x) (σ y)) k)).Adj x y) ∧
        Position.u q < (pairs T T (fun x y => ¬O (σ x) (σ y)):ℝ)) ≤ 1/10 := by
  let μ := base size hS hV hε hb
  let R := fun (W : ReadySample S V q D) (η : W.val → Draw S K) =>
    Copies (atlas β (fun j : W.val => j.val) η) G
      (fun k => allowed η k ∧ Keep (atlas β (fun j : W.val => j.val) η)
        (fun x y => O (σ x) (σ y)) k)
  let E := fun (T : Finset (V × Addr K)) (i : Σ W : ReadySample S V q D, GoodDraws β G W) =>
    ∀ x ∈ T, ∀ y ∈ T, ¬(R i.1 i.2.val).Adj x y
  let f := fun T : Finset (V × Addr K) =>
    Set.InjOn Prod.fst (T : Set (V × Addr K)) ∧
      Position.u q < (pairs T T (fun x y => ¬O (σ x) (σ y)):ℝ)
  let b₁ := Real.exp (-(Position.u q * d q)/(64*(n q:ℝ)))
  let b₂ := Real.exp (-(Position.u q * d q)/(8*(n q:ℝ)) * Position.hit q)
  have hq : 2 ≤ q := by have := size.seed; omega
  have he : 1 ≤ q := by omega
  have hT : ∀ T : Finset (V × Addr K), T.card ≤ t q → f T → (μ.bind second).P (E T) ≤ 2 * b₁ + 2 * b₂ := by
    rintro T ht ⟨inj,many⟩
    let poor := fun W : Finset (S ↪ V) => ¬ Position.u q * d q / (8*(n q:ℝ)) ≤
      ((W ∩ target G (T.image Prod.fst) (targets T O σ)).card:ℝ)
    have hfirst : μ.P (fun W => poor W.val) ≤ 2 * b₁ :=
      (P_base size hS hV hε hb poor).trans (mul_le_mul_of_nonneg_left
        (target_law G T O σ size hS hV hd ht inj refl many.le) (by norm_num))
    refine le_trans (μ.P_bind_except second (E T) (fun W => poor W.val)
      (show 0 ≤ 2 * b₂ by unfold b₂; positivity) ?_) (add_le_add hfirst le_rfl)
    intro W hw
    let F := fun η : W.val → Draw S K => ∀ x ∈ T, ∀ y ∈ T, ¬(R W η).Adj x y
    refine (hsecond W F).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have h := fixed_miss β G T O σ W.val he hq hS hK sym thin (not_not.mp hw)
    rw [←neg_div] at h
    exact h
  have hcard : Fintype.card (V × Addr K) = N q := by
    rw [Fintype.card_prod,hV,card_addr hK,Scale.N]
  refine le_trans (Law.P_mono ?_) (((μ.bind second).P_nonempty_sets E f (t q)
      (2 * b₁ + 2 * b₂) (by unfold b₁ b₂; positivity) hT).trans ?_)
  · rintro i ⟨T,ht,inj,none,many⟩
    refine ⟨T,?_,ht,⟨inj,many⟩,none⟩
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at many
    simp only [pairs,empty_product,filter_empty,card_empty,Nat.cast_zero] at many
    exact not_lt.mpr (show 0 ≤ Position.u q by unfold Position.u; positivity) many
  · rw [hcard,←mul_add,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

end
end PL567.Lift
end

section
/- Joining the two deterministic independent-set obstructions, Liu §7. -/
namespace PL567.Frame
open Finset
open scoped Classical
noncomputable section

variable {U V : Type} {p p' : Frame U V} {q : ℕ} {σ : Equiv.Perm U}
  {G G' R R' : SimpleGraph U}

def Wins (p p' : Frame U V) (G' R : SimpleGraph U) (q : ℕ) (σ : Equiv.Perm U) : Prop :=
  ∀ X : Finset U, X.card ≤ Scale.t q → Set.InjOn p.label X →
    (∀ x ∈ X, ∀ y ∈ X, ¬R.Adj x y) →
      (pairs X X (fun x y => ¬p'.Blocked G' (σ x) (σ y)):ℝ) ≤
        (Scale.t q:ℝ)^2 / (q:ℝ)^(Scale.gamma/2)

def Local (p : Frame U V) (R : SimpleGraph U) (q : ℕ) : Prop :=
  ∀ w, ∀ X : Finset U, (∀ x ∈ X, p.Nbr w x) →
    (∀ x ∈ X, ∀ y ∈ X, ¬R.Adj x y) → 12*R₀*X.card < Scale.t q

variable [Fintype U] [Fintype V]

lemma Wins.impossible (wins : p.Wins p' G' R q σ) (hq : Scale.Wide q)
    (hp : p'.Profile q) (mix : p'.Mixed G' (Scale.h q))
    (cand : ∀ ⦃x y⦄, G'.Adj x y → p'.Candidate x y)
    (loc : p'.Local R' q) {T : Finset U} (size : T.card=Scale.t q)
    (big : Scale.t q ≤ 3 * (T.image p.label).card)
    (a : ∀ x ∈ T, ∀ y ∈ T, ¬R.Adj x y)
    (b : ∀ x ∈ T, ∀ y ∈ T, ¬R'.Adj (σ x) (σ y)) : False := by
  have he : (T : Set U).SurjOn p.label (T.image p.label) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact ⟨x,hx,rfl⟩
  obtain ⟨X,hX,inj,eq⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ he
  have hx : X ⊆ T := hX
  have hm := wins X ((card_le_card hx).trans_eq size) inj (fun x u y v => a x (hx u) y (hx v))
  have hcount : Scale.t q ≤ 3 * (X.map σ.toEmbedding).card := by
    rw [card_map,← card_image_of_injOn inj,eq]; exact big
  rw [pairs_perm σ X X (fun x y => ¬p'.Blocked G' x y)] at hm
  obtain ⟨w,hw⟩ := hp.concentrate hq mix cand hcount hm
  refine (not_lt.mpr hw) (loc w _ (fun _ hu => (mem_filter.mp hu).2) ?_)
  intro x ex y ey
  obtain ⟨x',ex',rfl⟩ := mem_map.mp (mem_filter.mp ex).1
  obtain ⟨y',ey',rfl⟩ := mem_map.mp (mem_filter.mp ey).1
  exact b _ (hx ex') _ (hx ey')

lemma sparse_join (hq : Scale.Wide q)
    (hp : p.Profile q) (hp' : p'.Profile q)
    (mix : p.Mixed G (Scale.h q)) (mix' : p'.Mixed G' (Scale.h q))
    (cand : ∀ ⦃x y⦄, G.Adj x y → p.Candidate x y)
    (cand' : ∀ ⦃x y⦄, G'.Adj x y → p'.Candidate x y)
    (win : p.Wins p' G' R q σ) (win' : p'.Wins p G R' q σ.symm)
    (loc : p.Local R q) (loc' : p'.Local R' q)
    (unif : Position.Uniform p.label p'.label q σ) :
    PL567.Sparse (R ⊔ R'.comap σ) (Scale.t q) := by
  intro W hW
  obtain ⟨T,ht,ct⟩ := exists_subset_card_eq hW
  by_contra! hn
  have a : ∀ x ∈ T, ∀ y ∈ T, ¬R.Adj x y :=
    fun x hx y hy e => hn x (ht hx) y (ht hy) (.inl e)
  have b : ∀ x ∈ T, ∀ y ∈ T, ¬R'.Adj (σ x) (σ y) :=
    fun x hx y hy e => hn x (ht hx) y (ht hy) (.inr e)
  rcases unif T ct with h|h
  · exact win.impossible hq hp' mix' cand' loc' ct h a b
  · have he : (T.map σ.toEmbedding).image p'.label = T.image (p'.label ∘ σ) := by
      rw [map_eq_image,image_image]; rfl
    refine win'.impossible hq hp mix cand loc (T:=T.map σ.toEmbedding)
      (by rw [card_map,ct]) (by rw [he];exact h) ?_ ?_
    · intro x hx y hy
      obtain ⟨x',hx',rfl⟩ := mem_map.mp hx
      obtain ⟨y',hy',rfl⟩ := mem_map.mp hy
      exact b x' hx' y' hy'
    · intro x hx y hy
      obtain ⟨x',hx',rfl⟩ := mem_map.mp hx
      obtain ⟨y',hy',rfl⟩ := mem_map.mp hy
      simpa using a x' hx' y' hy'

end
end PL567.Frame
end

section
/- A single construction, keeping its original choices separate from the
   deletions depending on the other side (P. Liu §§5–7). -/
namespace PL567
open Finset
open scoped Classical
noncomputable section

structure Board (U V : Type) where
  p : Frame U V
  B : SimpleGraph U
  H : Finset (Finset (Finset U))
  J : (U → U → Prop) → SimpleGraph U

namespace Board
variable {U V : Type}

def O (b : Board U V) := b.p.Blocked b.B

def against (b : Board U V) (σ : Equiv.Perm U) (x y : U) := b.O (σ x) (σ y)

def trim (b : Board U V) (O : U → U → Prop) : SimpleGraph U where
  Adj x y := b.B.Adj x y ∧ ¬O x y ∧ ¬O y x
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def R (b : Board U V) (O : U → U → Prop) := b.J O ⊔ b.trim O

def A (b c : Board U V) (q : ℕ) (σ : Equiv.Perm U) :=
  b.p.Wins c.p c.B (b.J (c.against σ)) q σ

def C (b c : Board U V) (q : ℕ) (σ : Equiv.Perm U) := b.p.Pass b.B c.O q σ

structure Ok [Fintype U] [Fintype V] (b : Board U V) (q D : ℕ) : Prop where
  profile : b.p.Profile q
  mix : b.p.Mixed b.B (Scale.h q)
  cand : ∀ ⦃x y⦄, b.B.Adj x y → b.p.Candidate x y
  stars : Position.Stars b.H 16 q D
  sparse : Position.Sparse b.O q
  safe : PL567.Safe (b.p.J ⊔ b.B)
  supp : Supplement b.p.J b.B
  retain : ∀ O, Retains (b.p.J ⊔ b.B) (b.R O) O
  local_cap : ∀ (c : Board U V) (σ : Equiv.Perm U),
    Position.Clean b.H c.O q D σ → b.C c q σ → b.p.Local (b.R (c.against σ)) q

lemma A.wins {b c : Board U V} {q : ℕ} {σ : Equiv.Perm U} (h : b.A c q σ) :
    b.p.Wins c.p c.B (b.R (c.against σ)) q σ :=
  fun X hx inj ne => h X hx inj (fun x ex y ey adj => ne x ex y ey (Or.inl adj))

end Board
end
end PL567
end

section
/- Apply the common-label guarantee before observing the supplementary
   graph of the current board. The event Meet depends on the frames alone. -/
namespace PL567.Board
open Scale Finset
open scoped Classical
noncomputable section

variable {U V I : Type} [Fintype U] [Fintype V] [DecidableEq U] [Fintype I] {q : ℕ}

theorem C_bound (μ : Law I) (p : I → Frame U V)
    (b : ∀ i, (p i).Extra q → Board U V)
    (bp : ∀ i z, (b i z).p = p i) (bB : ∀ i z, (b i z).B = (p i).B z.val)
    (hq : 10^12 ≤ q) (hu : Fintype.card U = N q) (hb : 1000 * supConst K₁ K₂ ≤ (q:ℝ))
    (hp : ∀ i, (p i).Profile q) (mix : ∀ i, (p i).Mixed ⊥ (h q))
    (c : Board U V) (hc : c.p.Mixed c.B (h q)) (σ : Equiv.Perm U) :
    (μ.bind (fun i => (p i).extra (hp i) hq hu hb)).P (fun t =>
      Position.Meet (b t.1 t.2).p c.p q σ ∧ ¬(b t.1 t.2).C c q σ) ≤ 1/10 := by
  apply Law.P_bind_bound
  intro i
  dsimp only
  simp only [C,bp,bB]
  by_cases m : Position.Meet (p i) c.p q σ
  · simp only [m,true_and]
    let F := fun z => ¬(p i).Pass ((p i).B z) c.O q σ
    have ht := (hp i).pass_cost hq hu (mix i) hc m
    exact ((p i).P_extra (hp i) hq hu hb F).trans
      ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num))
  · simp only [m,false_and,Law.P_false]
    norm_num

end
end PL567.Board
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
/- Coordinate change and final board pairing for Liu §§6–7.
   The two laws are sampled before the deletions.  Retention is then
   evaluated separately against each side's pre-deletion blocking relation. -/
namespace PL567
open Filter Finset
open scoped Classical
noncomputable section

variable {U V : Type} {G R : SimpleGraph U} {x y : U} {O : U → U → Prop}

lemma D.reindex {σ : Equiv.Perm U} (p : D (G.comap σ) x y) : D G (σ x) (σ y) := by
  obtain ⟨a,b,p⟩ := p
  exact ⟨σ a,σ b,p.root,p.xa,p.xb,p.ya,p.yb,σ.injective.ne p.ne⟩

lemma Safe.reindex (h : Safe G) (σ : Equiv.Perm U) : Safe (G.comap σ) := by
  refine ⟨fun _ _ d e => h.1 d.reindex e, fun _ _ _ p r e => h.2 p.reindex r.reindex e⟩

lemma Blocks.reindex (h : Blocks G O) (σ : Equiv.Perm U) :
    Blocks (G.comap σ) (fun x y => O (σ x) (σ y)) := by
  constructor
  · rintro x y ne ⟨z,xz,yz⟩
    exact h.pair (σ.injective.ne ne) ⟨σ z,xz,yz⟩
  · rintro x y ne ⟨z,xz,yz⟩
    exact h.path (σ.injective.ne ne) ⟨σ z,xz,yz.reindex⟩

  · rintro x y ne ⟨z,xz,yz⟩
    exact h.double (σ.injective.ne ne) ⟨σ z,xz.reindex,yz.reindex⟩

lemma Retains.reindex (σ : Equiv.Perm U)
    (h : Retains G R (fun x y => O (σ.symm x) (σ.symm y))) :
    Retains (G.comap σ) (R.comap σ) O := by
  constructor
  · intro x y e
    exact h.sub (show R.Adj (σ x) (σ y) from e)
  · intro x y e
    simpa using h.edge (show R.Adj (σ x) (σ y) from e)
  · intro x y d
    simpa using h.page d.reindex

namespace Board
variable [Fintype U] [Fintype V] {b c : Board U V} {q d : ℕ}

theorem Ok.safe_pair (hb : b.Ok q d) (hc : c.Ok q d) (σ : Equiv.Perm U) :
    Safe (b.R (c.against σ) ⊔ (c.R (b.against σ.symm)).comap σ) :=
  Safe.interlace hb.safe (hc.safe.reindex σ) (Frame.blocks hb.supp)
    ((Frame.blocks hc.supp).reindex σ) (hb.retain (c.against σ))
    (Retains.reindex (O:=b.O) σ (hc.retain (b.against σ.symm)))

theorem Ok.combine (hq : Scale.Wide q) (hb : b.Ok q d) (hc : c.Ok q d)
    (σ : Equiv.Perm U) (hu : Position.Uniform b.p.label c.p.label q σ)
    (ck : Position.Clean b.H c.O q d σ) (ck' : Position.Clean c.H b.O q d σ.symm)
    (a : b.A c q σ) (a' : c.A b q σ.symm) (s : b.C c q σ) (s' : c.C b q σ.symm) :
    ∃ R : SimpleGraph U, Safe R ∧ Sparse R (Scale.t q) :=
  ⟨_,hb.safe_pair hc σ,Frame.sparse_join hq hb.profile hc.profile hb.mix hc.mix
    hb.cand hc.cand a.wins a'.wins (hb.local_cap c σ ck s) (hc.local_cap b σ.symm ck' s') hu⟩

theorem assemble : ∀ᶠ q : ℕ in atTop, ∀ {U V I : Type} [Fintype U] [Fintype V] [Fintype I]
    (μ : Law I) (b : I → Board U V) (d : ℕ),
    Fintype.card U = Scale.N q → Fintype.card V = Scale.n q → 1 ≤ d → d ≤ q →
    (∀ i, (b i).Ok q d) →
    (∀ j σ, μ.P (fun i => Position.Thin (b i).p.label (b j).O q σ ∧ ¬(b i).A (b j) q σ) ≤ 1/10) →
    (∀ j σ, μ.P (fun i => Position.Meet (b i).p (b j).p q σ ∧ ¬(b i).C (b j) q σ) ≤ 1/10) →
    ∃ R : SimpleGraph U, Safe R ∧ Sparse R (Scale.t q) := by
  filter_upwards [Scale.wide_eventually,Position.pairing] with q hq pair
  intro U V I _ _ _ μ b d hu hv hd hd' ok a s
  obtain ⟨i,j,σ,g,f⟩ := pair μ (fun i => (b i).p) (fun i => (b i).O)
    (fun i => (b i).H) d (fun i j => (b i).A (b j) q) (fun i j => (b i).C (b j) q)
    hu hv hd hd' (fun i => (ok i).profile) (fun i => (ok i).stars)
    (fun _ _ _ => Frame.Blocked.symm) (fun i => (ok i).sparse) a s
  obtain ⟨unif,_,_,ck,ai,si⟩ := g
  obtain ⟨_,_,_,ck',aj,sj⟩ := f
  exact Ok.combine hq (ok i) (ok j) σ unif ck ck' ai aj si sj

end Board
end
end PL567
end

section
/- The last independent draw. Distinct-label failures only inspect
   pre-supplement data of the current board, whereas common-neighbourhood
   failures are controlled by a conditional estimate on each fibre. -/
namespace PL567.Board
open Scale Finset Filter
open scoped Classical
noncomputable section

theorem upgrade : ∀ᶠ q : ℕ in atTop, ∀ {U V I : Type} [Fintype U] [Fintype V]
    [Fintype I] [DecidableEq U] (μ : Law I) (p : I → Frame U V)
    (J : I → (U → U → Prop) → SimpleGraph U) (b : ∀ i, (p i).Extra q → Board U V) (d : ℕ),
    (∀ i z, (b i z).p = p i) → (∀ i z, (b i z).B = (p i).B z.val) →
    (∀ i z, (b i z).J = J i) → 10^12 ≤ q → Fintype.card U = N q →
    1000 * supConst K₁ K₂ ≤ (q:ℝ) → (∀ i, (p i).Profile q) →
    (∀ i, (p i).Mixed ⊥ (h q)) → Fintype.card V = n q → 1 ≤ d → d ≤ q →
    (∀ i z, (b i z).Ok q d) →
    (∀ (c : Board U V) σ, μ.P (fun i => Position.Thin (p i).label c.O q σ ∧
      ¬(p i).Wins c.p c.B (J i (c.against σ)) q σ) ≤ 1/10) →
    ∃ R : SimpleGraph U, Safe R ∧ Sparse R (Scale.t q) := by
  filter_upwards [assemble] with q asm
  intro U V I _ _ _ _ μ p J b d bp bB bJ hq hu hb hp mix hv h₁ h₂ ok a
  let law := fun i => (p i).extra (hp i) hq hu hb
  let board := fun t : Σ i, (p i).Extra q => b t.1 t.2
  refine asm (μ.bind law) board d hu hv h₁ h₂ (fun t => ok t.1 t.2) ?_ ?_
  · intro j σ
    let c := board j
    let F := fun i => Position.Thin (p i).label c.O q σ ∧
      ¬(p i).Wins c.p c.B (J i (c.against σ)) q σ
    refine le_trans (μ.P_bind_except law _ F (b:=0) le_rfl ?_) ?_
    · intro i hi
      simp only [board,A,bp i,bJ i]
      change (law i).P (fun _ => F i) ≤ 0
      simp only [hi,Law.P_false,le_refl]
    · rw [add_zero]
      exact a c σ
  · intro j σ
    exact C_bound μ p b bp bB hq hu hb hp mix (board j) (ok j.1 j.2).mix σ

end
end PL567.Board
end

section
/- Separable kernels and Frobenius recurrences for the quadric in Geo567. -/
namespace PL567.Geo
open Finset
open scoped Classical

variable {A K : Type} [Field K]

/-- A sum of at most n separated products. -/
def Split (n : ℕ) (f : A → A → K) : Prop :=
  ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ n ∧
      ∃ a b : B → A → K, ∀ x y, f x y = ∑ i, a i x * b i y

namespace Split
variable {m n : ℕ} {f g : A → A → K}

theorem congr (hf : Split m f) (h : ∀ x y, f x y = g x y) : Split m g := by
  rwa [← funext (fun x => funext (h x))]

theorem mono (hf : Split m f) (h : m ≤ n) : Split n f := by
  obtain ⟨B,t,hb,rest⟩ := hf
  exact ⟨B,t,hb.trans h,rest⟩

theorem single (a b : A → K) : Split 1 (fun x y => a x * b y) :=
  ⟨Unit,inferInstance,by simp,fun _ => a, fun _ => b, fun _ _ => by simp⟩

theorem left (a : A → K) : Split 1 (fun x _ : A => a x) :=
  (single a (fun _ => 1)).congr fun _ _ => mul_one _

theorem right (a : A → K) : Split 1 (fun _ y : A => a y) :=
  (single (fun _ => 1) a).congr fun _ _ => one_mul _

theorem add (hf : Split m f) (hg : Split n g) : Split (m+n) (fun x y => f x y + g x y) := by
  obtain ⟨B,t,hb,a,b,hab⟩ := hf
  obtain ⟨C,u,hc,c,d,hcd⟩ := hg
  refine ⟨B ⊕ C,inferInstance,?_,Sum.elim a c,Sum.elim b d,?_⟩
  · rw [Fintype.card_sum]; exact Nat.add_le_add hb hc
  · intro x y
    dsimp only
    rw [Fintype.sum_sum_type,hab,hcd]
    rfl

theorem mul (hf : Split m f) (hg : Split n g) : Split (m*n) (fun x y => f x y * g x y) := by
  obtain ⟨B,t,hb,a,b,hab⟩ := hf
  obtain ⟨C,u,hc,c,d,hcd⟩ := hg
  refine ⟨B × C,inferInstance,?_,fun i x => a i.1 x * c i.2 x,
    fun i y => b i.1 y * d i.2 y,?_⟩
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul hb hc
  · intro x y
    dsimp only
    rw [Fintype.sum_prod_type,hab,hcd,sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    ring

/-- Rank lower bound by an injection of finite function spaces. -/
theorem points [Fintype K] (hf : Split n f) {I : Type} [Fintype I] (p : I → A)
    (h : ∀ u : I → K, (∀ x : I, ∑ y, f (p x) (p y) * u y = 0) → u = 0) :
    Fintype.card I ≤ n := by
  obtain ⟨B,t,hb,a,b,hab⟩ := hf
  let T : (I → K) → (B → K) := fun u i => ∑ y, b i (p y) * u y
  have hi : Function.Injective T := by
    intro u v huv
    apply sub_eq_zero.mp
    apply h
    intro x
    simp only [hab,sum_mul,Pi.sub_apply,mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [← mul_sum]
    have hi : ∑ y, b i (p y) * (u y - v y) = 0 := by
      simp only [mul_sub,sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun huv i)
    rw [hi,mul_zero]
  have hc := Fintype.card_le_of_injective T hi
  rw [Fintype.card_fun,Fintype.card_fun] at hc
  apply le_trans _ hb
  exact le_of_not_gt fun hlt => (Nat.pow_lt_pow_right Fintype.one_lt_card hlt).not_ge hc

variable [CharP K 2]

theorem frob (hf : Split n f) (j : ℕ) : Split n (fun x y => (f x y)^(2^j)) := by
  obtain ⟨B,t,hb,a,b,hab⟩ := hf
  refine ⟨B,t,hb,fun i x => a i x ^ (2^j), fun i y => b i y ^ (2^j),?_⟩
  intro x y
  dsimp only
  rw [hab,← iterateFrobenius_def,map_sum]
  simp only [iterateFrobenius_def,mul_pow]

theorem square (hf : Split n f) : Split n (fun x y => (f x y)^2) := by
  simpa using hf.frob 1

theorem powBits (hf : Split n f) (j : ℕ) : Split (n^j) (fun x y => (f x y)^(2^j-1)) := by
  induction j with
  | zero =>
    simpa using (left (fun _ : A => (1 : K)))
  | succ j ih =>
    rw [pow_succ n]
    apply (ih.square.mul hf).congr
    intro x y
    rw [←pow_mul, ←pow_succ]
    congr 1
    rw [pow_succ]
    have : 0 < 2^j := Nat.two_pow_pos j
    omega

end Split

variable [CharP K 2]

theorem coordSplit (K : Type) [Field K] [CharP K 2] (k : Fin 4) :
    Split 2 (fun x y : Cell K => x k - y k) :=
  ((Split.left (fun x : Cell K => x k)).add
    (Split.right (fun x : Cell K => x k))).congr fun _ _ => (CharTwo.sub_eq_add _ _).symm

theorem rSplit (β : K) :
    Split 4 (fun x y : Cell K => R β (x 2-y 2) (x 3-y 3)) := by
  let r := fun x : Cell K => R β (x 2) (x 3)
  let c := fun k : Fin 4 => fun x : Cell K => x k
  exact ((((Split.left r).add (Split.right r)).add (Split.single (c 2) (c 3))).add
      (Split.single (c 3) (c 2))).congr fun _ _ => (R_sub β _ _ _ _).symm

theorem qSplit (β : K) :
    Split 6 (fun x y : Cell K => Q β (x-y)) := by
  let c := fun k : Fin 4 => fun x : Cell K => x k
  have h := (((Split.single (c 0) (c 1)).add (Split.single (c 1) (c 0))).add
      (Split.single (c 2) (c 3))).add (Split.single (c 3) (c 2))
  exact (((Split.left (Q β)).add (Split.right (Q β))).add h).congr fun x y => (Q_sub β x y).symm

omit [CharP K 2] in
private theorem poly_step (x y r z : K) (h : z = x*y + r) (j : ℕ) :
    x * r * (x ^ (2^j-1) * z ^ (2^j-1))^2 +
      x ^ (2^(j+1)) * y * (z ^ (2^j-1))^2 =
    x ^ (2^(j+1)-1) * z ^ (2^(j+1)-1) := by
  have hp : 0 < 2^j := Nat.two_pow_pos j
  have ht : 2^(j+1) = (2^j-1)*2 + 1 + 1 := by rw [pow_succ]; omega
  rw [ht,Nat.add_sub_cancel,pow_succ x,pow_succ x,pow_succ z,pow_mul x,pow_mul z]
  rw [h]
  ring

private theorem cost_step (j : ℕ) :
    2 * 4 * ((1+j)*(2^j)^3) + 2 * 2 * 6^j ≤ (1 + (j+1)) * (2^(j+1))^3 := by
  have hp : 6^j ≤ (2^j)^3 := by
    rw [← pow_mul, Nat.mul_comm j, pow_mul]
    exact Nat.pow_le_pow_left (by decide : 6 ≤ 2^3) j
  apply le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul (show 2 * 2 ≤ 8 from by decide) hp) _)
  rw [pow_succ 2 j]
  exact le_of_eq (by ring)

def cost : ℕ → ℕ
  | 0 => 1
  | j + 1 => 2 * 4 * cost j + 2 * 2 * 6^j

theorem cost_le (j : ℕ) : cost j ≤ (1+j)*(2^j)^3 := by
  induction j with
  | zero => simp [cost]
  | succ j ih =>
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _) (cost_step j)

theorem cost_exact (j : ℕ) : cost j + 2*6^j = 3*(2^j)^3 := by
  induction j with
  | zero => simp [cost]
  | succ j ih =>
    rw [cost, pow_succ 2 j, pow_succ 6 j]
    calc
      _ = 8*(cost j + 2*6^j) := by ring
      _ = _ := by rw [ih]; ring

/-- A binary recurrence replaces extension-field factorization:
    F(2w) = X R F(w)² + X^(2w) Y (Q^(w-1))². -/
theorem splitFactor {X Y R Z : A → A → K}
    (hx : Split 2 X) (hy : Split 2 Y) (hr : Split 4 R)
    (hz : Split 6 Z) (he : ∀ x y, Z x y = X x y * Y x y + R x y) (j : ℕ) :
    Split (cost j) (fun x y => X x y ^ (2^j-1) * Z x y ^ (2^j-1)) := by
  induction j with
  | zero => simpa [cost] using (Split.left (fun _ : A => (1 : K)))
  | succ j ih =>
    have h₁ := (hx.mul hr).mul ih.square
    have h₂ := ((hx.frob (j+1)).mul hy).mul (hz.powBits j).square
    exact (h₁.add h₂).congr fun x y =>
      poly_step (X x y) (Y x y) (R x y) (Z x y) (he x y) j

def kernel (β : K) (k : Fin 4) (e j : ℕ) (x y : Cell K) : K :=
  (x k - y k)^(2^j-1) * (1 + Q β (x-y)^(2^e-1))

theorem kernel_split (β : K) {k : Fin 4} (hk : k = 0 ∨ k = 1) (e j : ℕ) (le : j ≤ e) :
    Split (2^j + 6^(e-j)*cost j) (kernel β k e j) := by
  let l : Fin 4 := if k = 0 then 1 else 0
  have he : ∀ x y : Cell K, Q β (x-y) =
      (x k-y k)*(x l-y l) + R β (x 2-y 2) (x 3-y 3) := by
    intro x y
    rcases hk with hk|hk
    · subst k; rfl
    · subst k
      change (x 0-y 0)*(x 1-y 1) + _ = (x 1-y 1)*(x 0-y 0) + _
      rw [mul_comm]; rfl
  have hΓ := splitFactor (coordSplit K k) (coordSplit K l) (rSplit β) (qSplit β) he j
  have hψ := ((qSplit β).powBits (e-j)).frob j
  have hF := ((coordSplit K k).powBits j).add (hψ.mul hΓ)
  have hpow : 2^e - 1 = (2^(e-j)-1)*2^j + (2^j-1) := by
    have hc := Nat.two_pow_pos (e-j)
    have hj := Nat.two_pow_pos j
    have heq : 2^e = ((2^(e-j)-1)+1)*2^j := by
      rw [Nat.sub_add_cancel hc,←pow_add,Nat.sub_add_cancel le]
    rw [heq,add_mul,one_mul]
    omega
  apply hF.congr
  intro x y
  simp only [kernel,hpow,pow_add,pow_mul]
  ring
end PL567.Geo
end

section
/- Vandermonde blocks and the dyadic count for separated flat sets. -/
namespace PL567.Geo
open Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 2]

theorem diff_pow_sum (x y : K) (j : ℕ) :
    (x-y)^(2^j-1) = ∑ i : Fin (2^j), x^i.val * y^(2^j-1-i.val) := by
  have hp := Nat.two_pow_pos j
  by_cases h : x = y
  · subst y
    cases j with
    | zero => simp
    | succ j =>
      have hk : 0 < 2^(j+1)-1 := by rw [pow_succ]; have := Nat.two_pow_pos j; omega
      rw [sub_self,zero_pow hk.ne']
      trans ∑ _ : Fin (2^(j+1)), x^(2^(j+1)-1)
      · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
            CharTwo.two_eq_zero,zero_pow (Nat.succ_ne_zero j),zero_mul]
      · apply sum_congr rfl
        intro i _
        rw [←pow_add, Nat.add_sub_of_le (show i.val ≤ 2^(j+1)-1 from by omega)]
  · apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [←pow_succ,Nat.sub_add_cancel hp,sub_pow_expChar_pow (p := 2),
      Fin.sum_univ_eq_sum_range (fun i => x^i*y^(2^j-1-i)),geom_sum₂_mul]

theorem block {j : ℕ} (a : Fin (2^j) → K) (ha : Function.Injective a)
    (u : Fin (2^j) → K)
    (h : ∀ i, ∑ l, (a i-a l)^(2^j-1)*u l = 0) : u = 0 := by
  let v : Fin (2^j) → K := fun k => ∑ l, u l * a l ^ (2^j-1-k.val)
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero ha
    intro i
    simp only [v,mul_sum]
    rw [sum_comm]
    refine Eq.trans ?_ (h i)
    apply sum_congr rfl
    intro l _
    rw [diff_pow_sum,sum_mul]
    apply sum_congr rfl
    intro k _
    ring
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ha
  intro k
  have hk : 2^j-1-k.rev.val = k.val := by rw [Fin.val_rev]; omega
  simpa only [v,hk,Pi.zero_apply] using congrFun hv k.rev

variable [Fintype K]

private theorem oriented {β : K} {ι : Type} [Fintype ι] {k : Fin 4}
    (hk : k = 0 ∨ k = 1) {e j : ℕ} (card : Fintype.card K = 2^e) (le : j ≤ e)
    (a : ι → Fin (2^j) → Cell K)
    (flat : ∀ i s t, Q β (a i s - a i t) = 0)
    (inj : ∀ i, Function.Injective (fun t => a i t k))
    (sep : ∀ i l, i ≠ l → ∀ s t, Q β (a i s - a l t) ≠ 0) :
    Fintype.card ι * 2^j ≤ 2^j + 6^(e-j)*cost j := by
  have hq : 0 < 2^e - 1 := by
    rw [←card]
    exact Nat.sub_pos_of_lt Fintype.one_lt_card
  let p := fun z : ι × Fin (2^j) => a z.1 z.2
  have hoff (i l : ι) (hi : i ≠ l) (s t : Fin (2^j)) :
      kernel β k e j (a i s) (a l t) = 0 := by
    unfold kernel
    rw [← card,FiniteField.pow_card_sub_one_eq_one _ (sep i l hi s t),
      CharTwo.add_self_eq_zero,mul_zero]
  have hon (i : ι) (s t : Fin (2^j)) :
      kernel β k e j (a i s) (a i t) = (a i s k - a i t k)^(2^j-1) := by
    rw [kernel,flat,zero_pow hq.ne',add_zero,mul_one]
  have hc : Fintype.card (ι × Fin (2^j)) ≤ 2^j + 6^(e-j)*cost j := by
    apply (kernel_split β hk e j le).points p
    intro u hu
    have hblock (i : ι) : (fun t => u (i,t)) = 0 := by
      apply block (fun t => a i t k) (inj i)
      intro s
      have h := hu (i,s)
      rw [Fintype.sum_prod_type,sum_eq_single i] at h
      · simpa only [p,hon] using h
      · intro l _ hli
        apply sum_eq_zero
        intro t _
        rw [show p (i,s) = a i s from rfl,show p (l,t) = a l t from rfl,
          hoff i l hli.symm,zero_mul]
      · simp
    funext z
    exact congrFun (hblock z.1) z.2
  simpa only [Fintype.card_prod,Fintype.card_fin] using hc

private theorem oneClass {β : K} {ι : Type} {k : Fin 4} (hk : k = 0 ∨ k = 1)
    (J : Finset ι) (C : ι → Finset (Cell K))
    {e j : ℕ} (card : Fintype.card K = 2^e) (le : j ≤ e)
    (flat : ∀ i ∈ J, Flat β (C i))
    (inj : ∀ i ∈ J, CoordInj k (C i))
    (size : ∀ i ∈ J, 2^j ≤ (C i).card)
    (sep : ∀ i ∈ J, ∀ l ∈ J, i ≠ l → ∀ x ∈ C i, ∀ y ∈ C l, Q β (x-y) ≠ 0) :
    J.card * 2^j ≤ 2^j + 6^(e-j)*cost j := by
  have he (i : J) : Nonempty (Fin (2^j) ↪ ↥(C i)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,Fintype.card_coe]
    exact size i i.property
  let a (i : J) := Classical.choice (he i)
  rw [← Fintype.card_coe J]
  apply oriented hk card le (fun i t => (a i t).val) (β := β)
  · intro i s t
    exact flat i i.property _ (a i s).property _ (a i t).property
  · intro i s t hst
    exact (a i).injective (Subtype.ext
      (inj i i.property _ (a i s).property _ (a i t).property hst))
  · intro i l hil s t
    exact sep i i.property l l.property (fun h => hil (Subtype.ext h))
      _ (a i s).property _ (a l t).property

/-- Dyadic segment estimate, corresponding to Lemma 4.1. -/
theorem segments_cost {β : K} {ι : Type} (I : Finset ι) (C : ι → Finset (Cell K))
    (hg : Good β) (e j : ℕ) (card : Fintype.card K = 2^e) (le : j ≤ e)
    (flat : ∀ i ∈ I, Flat β (C i))
    (sep : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → ∀ x ∈ C i, ∀ y ∈ C l, Q β (x-y) ≠ 0) :
    (I.filter (fun i => 2^j ≤ (C i).card)).card * 2^j ≤
      2*(2^j + 6^(e-j)*cost j) := by
  let B := I.filter (fun i => 2^j ≤ (C i).card)
  let H := fun i => CoordInj 0 (C i)
  have bound (k : Fin 4) (hk : k = 0 ∨ k = 1) (J : Finset ι) (hs : J ⊆ B)
      (hi : ∀ i ∈ J, CoordInj k (C i)) :
      J.card * 2^j ≤ 2^j + 6^(e-j)*cost j := by
    have sub : J ⊆ I := hs.trans (filter_subset _ _)
    exact oneClass hk J C card le (fun i h => flat i (sub h)) hi
      (fun _ h => (mem_filter.mp (hs h)).2)
      (fun i h l hl => sep i (sub h) l (sub hl))
  change B.card * _ ≤ _
  rw [←card_filter_add_card_filter_not H,add_mul,two_mul]
  apply Nat.add_le_add
  · exact bound 0 (.inl rfl) _ (filter_subset _ _) fun _ h => (mem_filter.mp h).2
  · apply bound 1 (.inr rfl) _ (filter_subset _ _)
    intro i h
    have hI : i ∈ I := (mem_filter.mp (mem_filter.mp h).1).1
    exact (coord_inj hg (flat i hI)).resolve_left (mem_filter.mp h).2

theorem segments {β : K} {ι : Type} (I : Finset ι) (C : ι → Finset (Cell K))
    (hg : Good β) (e j : ℕ) (card : Fintype.card K = 2^e) (le : j ≤ e)
    (flat : ∀ i ∈ I, Flat β (C i))
    (sep : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → ∀ x ∈ C i, ∀ y ∈ C l, Q β (x-y) ≠ 0) :
    (I.filter (fun i => 2^j ≤ (C i).card)).card * 2^j ≤
      2*(2^j + 6^(e-j)*(1+j)*(2^j)^3) := by
  apply le_trans (segments_cost I C hg e j card le flat sep)
  rw [mul_assoc (6^(e-j))]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (cost_le j)) _)

/-- The strengthened recurrence removes the logarithmic factor. -/
theorem segments_sharp {β : K} {ι : Type} (I : Finset ι) (C : ι → Finset (Cell K))
    (hg : Good β) (e j : ℕ) (card : Fintype.card K = 2^e) (le : j ≤ e)
    (flat : ∀ i ∈ I, Flat β (C i))
    (sep : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → ∀ x ∈ C i, ∀ y ∈ C l, Q β (x-y) ≠ 0) :
    (I.filter (fun i => 2^j ≤ (C i).card)).card ≤ 8*6^(e-j)*(2^j)^2 := by
  apply le_of_mul_le_mul_right _ (Nat.two_pow_pos j)
  apply le_trans (segments_cost I C hg e j card le flat sep)
  have h₁ : 2^j ≤ 6^(e-j)*(2^j)^3 := by
    have hp : 1 ≤ 6^(e-j) := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    apply le_trans _ (Nat.le_mul_of_pos_left _ hp)
    simpa using Nat.pow_le_pow_right (Nat.two_pow_pos j) (by decide : 1 ≤ 3)
  have h₂ : cost j ≤ 3*(2^j)^3 := by have := cost_exact j; omega
  apply le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add h₁ (Nat.mul_le_mul_left (6^(e-j)) h₂)))
  exact le_of_eq (by ring)

end PL567.Geo
end

section
/- Geometric dyadic summation, with a slightly shifted threshold. -/
namespace PL567.Geo
open Finset
open scoped Classical

def cutoff (e : ℕ) := 2^(e - e/2000000)

variable {K : Type} [Field K] [CharP K 2] [Fintype K]
variable {β : K} {ι : Type} (I : Finset ι) (C : ι → Finset (Cell K))
    (hg : Good β) (e : ℕ) (card : Fintype.card K = 2^e)
    (flat : ∀ i ∈ I, Flat β (C i))
    (sep : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → ∀ x ∈ C i, ∀ y ∈ C l, Q β (x-y) ≠ 0)

include hg card flat sep in
theorem short_nat (j : ℕ) (hj : j ≤ e) :
    ∑ i ∈ I with (C i).card < 2^j, (C i).card ≤ 48*6^(e-j)*(2^j)^3 := by
  induction j with
  | zero =>
    apply le_trans (b := 0) _ (Nat.zero_le _)
    exact (sum_eq_zero fun i hi => by simpa using (mem_filter.mp hi).2).le
  | succ j ih =>
    let U := I.filter fun i => (C i).card < 2^(j+1)
    have hj' : j ≤ e := by omega
    change ∑ i ∈ U, (C i).card ≤ _
    rw [← sum_filter_add_sum_filter_not U (fun i => (C i).card < 2^j)]
    have small : (U.filter fun i => (C i).card < 2^j) ⊆ I.filter fun i => (C i).card < 2^j :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    have big : (U.filter fun i => ¬(C i).card < 2^j) ⊆ I.filter fun i => 2^j ≤ (C i).card :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,le_of_not_gt (mem_filter.mp h).2⟩
    have hc := (card_le_card big).trans (segments_sharp I C hg e j card hj' flat sep)
    apply le_trans (Nat.add_le_add
      ((sum_le_sum_of_subset_of_nonneg small fun _ _ _ => Nat.zero_le _).trans (ih hj'))
      ((sum_le_card_nsmul _ _ (2^(j+1)) (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.le)).trans
       (Nat.mul_le_mul_right _ hc)))
    rw [show e-j = e-(j+1)+1 by omega,pow_succ 6, pow_succ 2 j]
    exact le_of_eq (by ring)

theorem six_bound : (6:ℝ) ≤ 2^((8:ℝ)/3) := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (8:ℝ)/3 * ↑(3:ℕ) = ↑(8:ℕ) by norm_num,Real.rpow_natCast]
  norm_num

theorem dyad_numeric (e n : ℕ) (h : 2 ≤ n) (h' : n ≤ 3) :
    (6:ℝ)^(e/2000000) * (2^(e-e/2000000))^n ≤
    2 * (2^e : ℝ)^((n:ℝ) + (8/3 - n)/2000000) := by
  have hk : e/2000000 ≤ e := by omega
  have ha : (↑(e/2000000) : ℝ) * 2000000 ≤ e := by exact_mod_cast (by omega : e/2000000*2000000 ≤ e)
  have hb : (e:ℝ) < (↑(e/2000000) + 1:ℝ) * 2000000 := by
    exact_mod_cast (by omega : e < (e/2000000+1)*2000000)
  have h₀ : (0:ℝ) < 2 := by norm_num
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) six_bound (e/2000000))
    (by positivity : (0:ℝ) ≤ (2^(e-e/2000000))^n))
  rw [← Real.rpow_mul_natCast h₀.le, ←pow_mul, ←Real.rpow_natCast (2:ℝ) ((e-e/2000000)*n),
      ← Real.rpow_add h₀,← Real.rpow_natCast_mul h₀.le, mul_comm (2:ℝ),← Real.rpow_add_one h₀.ne',
      Nat.cast_mul,Nat.cast_sub hk]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl <;> norm_num <;> linarith

include hg card flat sep in
theorem short {q : ℕ} (hq : q = 2^e) :
    (↑(∑ i ∈ I with (C i).card < cutoff e, (C i).card) : ℝ) ≤
      96 * (q : ℝ)^((3:ℝ) - 1/6000000) := by
  have h := short_nat I C hg e card flat sep (e-e/2000000) (Nat.sub_le _ _)
  rw [show e - (e-e/2000000) = e/2000000 by omega] at h
  unfold cutoff
  apply le_trans (Nat.cast_le.mpr h)
  simp only [hq,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  have hd := dyad_numeric e 3 (by decide) le_rfl
  rw [show (↑(3:ℕ):ℝ) + (8/3 - ↑(3:ℕ))/2000000 = (3:ℝ)-1/6000000 by norm_num] at hd
  linarith only [hd]

include hg card flat sep in
theorem long {q : ℕ} (hq : q = 2^e) :
    (↑(I.filter fun i => cutoff e ≤ (C i).card).card : ℝ) ≤
      16 * (q : ℝ)^((2:ℝ) + 1/3000000) := by
  have h := segments_sharp I C hg e (e-e/2000000) card (Nat.sub_le _ _) flat sep
  rw [show e - (e-e/2000000) = e/2000000 by omega] at h
  unfold cutoff
  apply le_trans (Nat.cast_le.mpr h)
  simp only [hq,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  have hd := dyad_numeric e 2 le_rfl (by decide)
  rw [show (↑(2:ℕ):ℝ) + (8/3 - ↑(2:ℕ))/2000000 = (2:ℝ)+1/3000000 by norm_num] at hd
  linarith only [hd]

include hg card flat sep in
theorem isolated {q : ℕ} (hq : q = 2^e) (hne : ∀ i ∈ I, (C i).Nonempty) :
    (I.card : ℝ) ≤ 8 * (q : ℝ)^((8:ℝ)/3) := by
  have h := segments_sharp I C hg e 0 card (Nat.zero_le _) flat sep
  have hf : (I.filter fun i => 2^0 ≤ (C i).card) = I :=
    filter_true_of_mem fun i hi => by simpa using card_pos.mpr (hne i hi)
  rw [hf] at h
  simp only [Nat.sub_zero,pow_zero,one_pow,mul_one] at h
  apply le_trans (Nat.cast_le.mpr h)
  simp only [hq,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (↑e:ℝ),Real.rpow_mul_natCast (by norm_num)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) six_bound e) (by norm_num)

end PL567.Geo
end

section
/- Deterministic structure behind Section 7.1. The nonbranching cells are
   grouped by their unique full transverse line. This also covers cells
   which become isolated only after the branching cells are removed. -/
namespace PL567.Geo
open Finset
open scoped Classical

noncomputable section
variable {K : Type} [Field K] [CharP K 2]
variable {β : K} {p r : Cell K} {d f : Dir K}

theorem touch (hg : Good β) (hp : p 3 ≠ 0) (_hr : r 3 ≠ 0)
    (hpq : Q β (r - p) = 0)
    (hd : trace β d p 0 = trace β f r 0) :
    r = trace β d p (r 3) := by
  have h : Q β (r - trace β d p 0) = 0 := by
    rw [hd, Q_symm, trace_diff, Q_smul, dir_null, mul_zero]
  exact common_trace hg hp.symm hpq h

omit [CharP K 2] in
theorem diff_layer (hne : r ≠ p) (hd : r = trace β d p (r 3)) : r 3 ≠ p 3 := by
  intro he
  apply hne
  rwa [he,trace_self] at hd

abbrev Line (K : Type) [Field K] := Cell K × Dir K

def line (β : K) (p : Cell K) (d : Dir K) : Line K := (trace β d p 0, d)

omit [CharP K 2] in
theorem line_eq (h : r = trace β d p (r 3)) : line β r d = line β p d := by
  unfold line
  conv_lhs => rw [h]
  rw [trace_trace]

theorem same_line (he : line β p d = line β r f) : Q β (r-p) = 0 := by
  have h₁ : trace β d p 0 = trace β f r 0 := congrArg Prod.fst he
  have h₂ : d = f := congrArg Prod.snd he
  subst f
  have h₃ := trace_null β d (trace β d p 0) (r 3) (p 3)
  rw [trace_trace,trace_trace,trace_self] at h₃
  conv at h₃ => lhs; arg 2; lhs; rw [←trace_trace β d p 0 (r 3),h₁,trace_trace,trace_self]
  exact h₃

variable {U : Type} {T : Finset U} {h : ℕ} {c : U → Cell K}
  {act : U → Dir K → Prop}

/-- The deterministic two-step property supplied by Lemma 6.3. -/
def Meet (β : K) (h : ℕ) (T : Finset U) (c : U → Cell K) (act : U → Dir K → Prop) : Prop :=
  ∀ X ⊆ T, ∀ Y ⊆ T, h ≤ (X : Finset U).card → h ≤ (Y : Finset U).card → Disjoint X Y →
    ∃ u ∈ X, ∃ v ∈ Y, ∃ d f : Dir K, act u d ∧ act v f ∧
       trace β d (c u) 0 = trace β f (c v) 0

def large [Fintype K] (T : Finset U) (c : U → Cell K) (h : ℕ) : Finset (Cell K) :=
  univ.filter fun p => h ≤ (T.filter fun u => c u = p).card

variable [Fintype K]
def links (β : K) (S : Finset (Cell K)) (p : Cell K) : Finset (Dir K) :=
  univ.filter fun d => ∃ r ∈ S, r ≠ p ∧ r = trace β d p (r 3)

theorem layers (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    (hp : p ∈ large T c h) (hr : r ∈ large T c h) (hne : r ≠ p)
    (hz : Q β (r - p) = 0) : r 3 ≠ p 3 := by
  let X := T.filter fun u => c u = p
  let Y := T.filter fun u => c u = r
  have hdis : Disjoint X Y := disjoint_left.mpr fun _ hu hv =>
    hne ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hu).2)
  obtain ⟨u,hu,v,hv,d,f,_,_,he⟩ := m X (filter_subset _ _) Y (filter_subset _ _)
    (mem_filter.mp hp).2 (mem_filter.mp hr).2 hdis
  have ep := (mem_filter.mp hu).2
  have er := (mem_filter.mp hv).2
  have hu' := hnz u (mem_filter.mp hu).1
  have hv' := hnz v (mem_filter.mp hv).1
  rw [ep,er] at he
  rw [ep] at hu'
  rw [er] at hv'
  exact diff_layer hne (touch hg hu' hv' hz he)

theorem mass {q : ℕ} (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    (hcard : Fintype.card K = q) : (large T c h).card ≤ q^3 := by
  let g := fun p : Cell K => (p 1,p 2,p 3)
  have hi : Set.InjOn g (large T c h : Set (Cell K)) := by
    intro p hp r hr he
    have h2 : p 2 = r 2 := congrArg (fun z => z.2.1) he
    have h1 : p 1 = r 1 := congrArg Prod.fst he
    have h3 : p 3 = r 3 := congrArg (fun z => z.2.2) he
    by_contra hn
    have hz : Q β (r-p) = 0 := by simp [Q,R,h1,h2,h3]
    exact layers hg hnz m hp hr (Ne.symm hn) hz h3.symm
  have hc := card_le_card_of_injOn g (fun x _ => mem_univ (g x)) hi
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,hcard] at hc
  simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using hc

theorem inactive (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    (hd : d ∈ links β (large T c h) p) :
    (T.filter fun u => c u = p ∧ ¬act u d).card < h := by
  obtain ⟨r,hr,hne,he⟩ := (mem_filter.mp hd).2
  let X := T.filter fun u => c u = p ∧ ¬act u d
  let Y := T.filter fun u => c u = r
  have hdis : Disjoint X Y := disjoint_left.mpr fun _ hu hv =>
    hne ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hu).2.1)
  by_contra! hX
  obtain ⟨u,hu,v,hv,d',f,hact,_,hd'⟩ := m X (filter_subset _ _) Y (filter_subset _ _)
    hX (mem_filter.mp hr).2 hdis
  have ep := (mem_filter.mp hu).2.1
  have er := (mem_filter.mp hv).2
  have hu' := hnz u (mem_filter.mp hu).1
  have hv' := hnz v (mem_filter.mp hv).1
  rw [ep,er] at hd'
  rw [ep] at hu'
  rw [er] at hv'
  have hz : Q β (r-p) = 0 := by
    conv => lhs; arg 2; lhs; rw [he]
    rw [trace_diff,Q_smul,dir_null,mul_zero]
  have he' := touch hg hu' hv' hz hd'
  have hdd : d' = d := trace_inj (diff_layer hne he) (he'.symm.trans he)
  exact (mem_filter.mp hu).2.2 (hdd ▸ hact)

variable {S : Finset (Cell K)}

theorem pair_links (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    (hp : p ∈ large T c h) (hr : r ∈ large T c h)
    (hne : r ≠ p) (hz : Q β (r-p) = 0) :
    ∃ d, d ∈ links β (large T c h) p ∧ d ∈ links β (large T c h) r ∧
      line β p d = line β r d := by
  obtain ⟨d,he,_⟩ := unique_trace hg hz (layers hg hnz m hp hr hne hz)
  have he' : p = trace β d r (p 3) := by rw [he,trace_trace,trace_self]
  exact ⟨d,mem_filter.mpr ⟨mem_univ _,r,hr,hne,he⟩,
    mem_filter.mpr ⟨mem_univ _,p,hp,hne.symm,he'⟩,(line_eq he).symm⟩

/-- No subscriptions, one line, or two distinct lines, as applicable. -/
def pick (β : K) (S : Finset (Cell K)) (p : Cell K) : Finset (Dir K) :=
  Classical.choose (exists_subset_card_eq (min_le_left (links β S p).card 2))

omit [CharP K 2] in
theorem pick_spec (β : K) (S : Finset (Cell K)) (p : Cell K) :
    pick β S p ⊆ links β S p ∧ (pick β S p).card = min (links β S p).card 2 :=
  Classical.choose_spec (exists_subset_card_eq (min_le_left (links β S p).card 2))

omit [CharP K 2] in
theorem pick_card (β : K) (S : Finset (Cell K)) (p : Cell K) : (pick β S p).card ≤ 2 :=
  (pick_spec β S p).2.le.trans (min_le_right _ _)

def slice (β : K) (S : Finset (Cell K)) (n : ℕ) :=
  S.filter fun p => (links β S p).card = n

def sole (β : K) (S : Finset (Cell K)) (p : Cell K) : Dir K :=
  if he : (links β S p).card = 1 then (card_eq_one.mp he).choose else (1,0)

def key (β : K) (S : Finset (Cell K)) (p : Cell K) := line β p (sole β S p)

omit [CharP K 2] in
theorem sole_spec (hp : p ∈ slice β S 1) :
    links β S p = {sole β S p} ∧ pick β S p = {sole β S p} := by
  have hc : (links β S p).card = 1 := (mem_filter.mp hp).2
  have he : links β S p = {sole β S p} := by
    rw [sole,dite_eq_left hc]
    exact (card_eq_one.mp hc).choose_spec
  refine ⟨he,?_⟩
  rw [←he]
  exact eq_of_subset_of_card_le (pick_spec β S p).1 (by rw [(pick_spec β S p).2,hc];decide)

def pieces (β : K) (S : Finset (Cell K)) (l : Line K) :=
  (slice β S 1).filter fun p => key β S p = l

theorem pieces_flat (β : K) (S : Finset (Cell K)) (l : Line K) : Flat β (pieces β S l) := by
  intro x hx y hy
  exact same_line ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm)

theorem pieces_sep (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    {l l' : Line K} (hne : l ≠ l') (hp : p ∈ pieces β (large T c h) l)
    (hr : r ∈ pieces β (large T c h) l') : Q β (p-r) ≠ 0 := by
  intro hz
  obtain ⟨hp',hpk⟩ := mem_filter.mp hp
  obtain ⟨hr',hrk⟩ := mem_filter.mp hr
  have hne' : p ≠ r := fun he => hne (hpk.symm.trans ((congrArg _ he).trans hrk))
  obtain ⟨d,hd,hd',he⟩ := pair_links hg hnz m (mem_filter.mp hr').1 (mem_filter.mp hp').1 hne' hz
  rw [(sole_spec hr').1] at hd
  rw [(sole_spec hp').1] at hd'
  apply hne
  rw [←hpk,←hrk,key,key,←eq_of_mem_singleton hd,←eq_of_mem_singleton hd']
  exact he.symm

theorem isolated_cells (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    {e q : ℕ} (card : Fintype.card K = 2^e) (hq : q = 2^e) :
    ((slice β (large T c h) 0).card : ℝ) ≤ 8 * (q:ℝ)^((8:ℝ)/3) := by
  apply isolated _ (fun x => {x}) hg e card _ _ hq (fun x _ => singleton_nonempty x)
  · intro i _ x hx y hy
    rw [eq_of_mem_singleton hx,eq_of_mem_singleton hy]
    simp [Q,R]
  · intro i hi l hl hil x hx y hy
    rw [eq_of_mem_singleton hx,eq_of_mem_singleton hy]
    intro hz
    obtain ⟨d,hd,_⟩ := pair_links hg hnz m (mem_filter.mp hl).1 (mem_filter.mp hi).1 hil hz
    exact (card_pos.mpr ⟨d,hd⟩).ne' (mem_filter.mp hl).2

def longLines (β : K) (S : Finset (Cell K)) (e : ℕ) :=
  (univ : Finset (Line K)).filter fun l => cutoff e ≤ (pieces β S l).card

def shortCells (β : K) (S : Finset (Cell K)) (e : ℕ) :=
  (slice β S 1).filter fun p => key β S p ∈
    (univ : Finset (Line K)).filter (fun l => (pieces β S l).card < cutoff e)

def multi (β : K) (S : Finset (Cell K)) :=
  S.filter fun p => 2 ≤ (links β S p).card

theorem long_lines (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    {e q : ℕ} (card : Fintype.card K = 2^e) (hq : q = 2^e) :
    ((longLines β (large T c h) e).card : ℝ) ≤ 16 * (q:ℝ)^((2:ℝ)+1/3000000) :=
  long univ _ hg e card (fun l _ => pieces_flat _ _ l)
    (fun _ _ _ _ hne _ hp _ hr => pieces_sep hg hnz m hne hp hr) hq

theorem short_cells (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    {e q : ℕ} (card : Fintype.card K = 2^e) (hq : q = 2^e) :
    ((shortCells β (large T c h) e).card : ℝ) ≤ 96 * (q:ℝ)^((3:ℝ)-1/6000000) := by
  rw [shortCells,←sum_card_fiberwise_eq_card_filter]
  exact short univ (pieces β (large T c h)) hg e card (fun l _ => pieces_flat _ _ l)
    (fun _ _ _ _ hne _ hp _ hr => pieces_sep hg hnz m hne hp hr) hq

def poor (β : K) (S : Finset (Cell K)) (e : ℕ) :=
  multi β S ∪ slice β S 0 ∪ shortCells β S e

omit [CharP K 2] in
theorem rich {e : ℕ} (hp : p ∈ S) (h : p ∉ poor β S e) :
    key β S p ∈ longLines β S e ∧ sole β S p ∈ pick β S p := by
  have h0 : (links β S p).card ≠ 0 :=
    fun he => h (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,he⟩)))
  have h2 : ¬ 2 ≤ (links β S p).card :=
    fun he => h (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,he⟩)))
  have h1 : p ∈ slice β S 1 := mem_filter.mpr ⟨hp,by omega⟩
  constructor
  · exact mem_filter.mpr ⟨mem_univ _,le_of_not_gt fun he =>
      h (mem_union_right _ (mem_filter.mpr ⟨h1,mem_filter.mpr ⟨mem_univ _,he⟩⟩))⟩
  · rw [(sole_spec h1).2]
    exact mem_singleton_self _

omit [CharP K 2] in
theorem rich_card {e : ℕ} (hp : p ∈ S) (h : p ∉ poor β S e) : (pick β S p).card = 1 := by
  have h0 : (links β S p).card ≠ 0 :=
    fun he => h (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,he⟩)))
  have h2 : ¬ 2 ≤ (links β S p).card :=
    fun he => h (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,he⟩)))
  rw [(pick_spec β S p).2]
  omega

theorem poor_weight (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    {e q : ℕ} (card : Fintype.card K = 2^e) (hq : q = 2^e) {a : ℝ} (ha : 0 ≤ a) :
    ∑ p ∈ poor β (large T c h) e, a^(pick β (large T c h) p).card ≤
      (q:ℝ)^3 * a^2 + 8*(q:ℝ)^((8:ℝ)/3) + 96*(q:ℝ)^((3:ℝ)-1/6000000)*a := by
  let S := large T c h
  let w := fun p => a^(pick β S p).card
  have hw (x y : Finset (Cell K)) : ∑ p ∈ x ∪ y, w p ≤ (∑ p ∈ x, w p) + ∑ p ∈ y, w p := by
    rw [←sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => pow_nonneg ha _)
  apply le_trans (hw (multi β S ∪ slice β S 0) (shortCells β S e))
  apply add_le_add
  · apply le_trans (hw (multi β S) (slice β S 0))
    apply add_le_add
    · have h₂ : ∑ p ∈ multi β S, w p ≤ (multi β S).card • a^2 := by
        apply sum_le_card_nsmul
        intro p hp
        exact le_of_eq (by unfold w; rw [(pick_spec β S p).2,min_eq_right (mem_filter.mp hp).2])
      rw [nsmul_eq_mul] at h₂
      apply h₂.trans
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (card_filter_le S _).trans (mass hg hnz m (card.trans hq.symm))
    · have h₀ : ∑ p ∈ slice β S 0, w p ≤ (slice β S 0).card • (1:ℝ) := by
        apply sum_le_card_nsmul
        intro p hp
        simp only [w,(pick_spec β S p).2,(mem_filter.mp hp).2,min_eq_left (by decide : 0 ≤ 2),
          pow_zero,le_rfl]
      rw [nsmul_eq_mul,mul_one] at h₀
      exact h₀.trans (isolated_cells hg hnz m card hq)
  · have h₁ : ∑ p ∈ shortCells β S e, w p ≤ (shortCells β S e).card • a := by
      apply sum_le_card_nsmul
      intro p hp
      simp only [w,(sole_spec (mem_filter.mp hp).1).2,card_singleton,pow_one,le_rfl]
    rw [nsmul_eq_mul] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (short_cells hg hnz m card hq) ha)

theorem full_weight (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    {e q : ℕ} (card : Fintype.card K = 2^e) (hq : q = 2^e) {a : ℝ} (ha : 0 ≤ a) :
    ∑ p ∈ large T c h, a^(pick β (large T c h) p).card ≤
      (q:ℝ)^3 * a^2 + 8*(q:ℝ)^((8:ℝ)/3) + 96*(q:ℝ)^((3:ℝ)-1/6000000)*a + (q:ℝ)^3*a := by
  let S := large T c h
  rw [←sum_filter_add_sum_filter_not S (fun p => p ∈ poor β S e)]
  apply add_le_add
  · apply le_trans _ (poor_weight hg hnz m card hq ha)
    exact sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_filter.mp hp).2)
      (fun _ _ _ => pow_nonneg ha _)
  · apply le_trans (sum_le_card_nsmul _ _ a (fun p hp => by
      rw [rich_card (mem_filter.mp hp).1 (mem_filter.mp hp).2,pow_one]))
    rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ ha
    exact_mod_cast (card_filter_le S _).trans (mass hg hnz m (card.trans hq.symm))

def Pass (β : K) (S : Finset (Cell K)) (p : Cell K) (active : Dir K → Prop) : Prop :=
  p ∈ S ∧ ∀ d ∈ pick β S p, active d

theorem loss (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    {q : ℕ} (hcard : Fintype.card K = q) :
    (T.filter fun u => ¬Pass β (large T c h) (c u) (act u)).card ≤ q^4 * (2*h) := by
  let S := large T c h
  let X := T.filter fun u => ¬Pass β S (c u) (act u)
  have hs (p : Cell K) : (X.filter fun u => c u = p).card ≤ 2*h := by
    by_cases hp : p ∈ S
    · let Y := fun d : Dir K => T.filter (fun u => c u = p ∧ ¬act u d)
      have hsub : (X.filter fun u => c u = p) ⊆ (pick β S p).biUnion Y := by
        intro u hu
        obtain ⟨huX,he⟩ := mem_filter.mp hu
        obtain ⟨huT,hf⟩ := mem_filter.mp huX
        rw [he] at hf
        have hh : ¬∀ d ∈ pick β S p, act u d := fun hh => hf ⟨hp,hh⟩
        push Not at hh
        obtain ⟨d,hd,hnd⟩ := hh
        exact mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨huT,he,hnd⟩⟩
      apply (card_le_card hsub).trans
      apply card_biUnion_le.trans
      apply le_trans (sum_le_card_nsmul _ _ h (fun _ hd =>
        (inactive hg hnz m ((pick_spec β S p).1 hd)).le))
      rw [nsmul_eq_mul,Nat.cast_id]
      exact Nat.mul_le_mul_right _ (pick_card β S p)
    · apply le_trans (card_le_card (filter_subset_filter (fun u => c u = p)
        (show X ⊆ T from filter_subset _ _)))
      have hh : ¬ h ≤ (T.filter fun u => c u = p).card :=
        fun hh => hp (mem_filter.mpr ⟨mem_univ _,hh⟩)
      omega
  have ht := sum_le_card_nsmul univ (fun p => (X.filter fun u => c u = p).card) (2*h) (fun p _ => hs p)
  rw [sum_card_fiberwise_eq_card_filter,card_univ, nsmul_eq_mul, Nat.cast_id] at ht
  simpa [Cell, hcard, Fintype.card_fun, X, S] using ht

end
end PL567.Geo
end
