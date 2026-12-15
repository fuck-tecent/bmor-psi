import Conjectures.Cuts.Refuteb00060f70a9973a6abaef17e.Sampling567

section
/- Proposition 5.2 of Liu.  Find a large shadow portion, then test the
   subportion outside the genuine neighbourhood, excluding that label.
   Each step uses precisely the same lower density obstruction. -/

namespace PL567
open Filter Finset
open scoped Classical
noncomputable section

namespace Scale
def Wide (q : ℕ) : Prop := 10^12 ≤ q ∧
  2 * (4 * (R₀:ℝ))^2 ≤ (q:ℝ)^(gamma/2)

lemma wide_eventually : ∀ᶠ q : ℕ in atTop, Wide q := by
  have h : Tendsto (fun q : ℕ => (q:ℝ)^(gamma/2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [gamma] : 0 < gamma/2)).comp tendsto_natCast_atTop_atTop
  exact (eventually_ge_atTop _).and (h.eventually (eventually_ge_atTop _))

variable {q : ℕ}

lemma Wide.enough (h : Wide q) {m : ℕ} (hm : t q ≤ 4*R₀*m) : Scale.h q ≤ m := by
  have hq := h.1
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
  have hq' : 4*R₀ ≤ q^5 := le_trans (le_trans (by decide : 4*R₀ ≤ 10^12) hq)
    (le_self_pow₀ (by omega) (by decide))
  have he : t q ≤ m * q^5 := by rw [mul_comm];exact hm.trans (Nat.mul_le_mul_right _ hq')
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast he

lemma Wide.uncrowded (h : Wide q) {m k : ℕ} (hm : t q ≤ 4*R₀*m)
    (hk : (k:ℝ) ≤ (t q:ℝ)^2 / (q:ℝ)^(gamma/2)) : 2*k ≤ m*m := by
  have hq := h.1
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hd : (0:ℝ)<(q:ℝ)^(gamma/2) := by positivity
  have ht : (t q:ℝ) ≤ 4*R₀*(m:ℝ) := by exact_mod_cast hm
  have he : 2*(k:ℝ) ≤ (m:ℝ)*m := by
    apply (mul_le_mul_iff_left₀ hd).mp
    rw [le_div_iff₀ hd] at hk
    linarith only [hk,pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2,
      mul_le_mul_of_nonneg_right h.2 (sq_nonneg (m:ℝ))]
  exact_mod_cast he

end Scale

namespace Frame
variable {U V : Type} {p : Frame U V} {G : SimpleGraph U} {X Y : Finset U} {q : ℕ}

lemma away_except (cand : ∀ ⦃x y⦄, G.Adj x y → p.Candidate x y) {x y : U} {w : V}
    (fx : p.F w x) (fy : p.F w y) (nx : ¬p.Nbr w x) (ny : ¬p.Nbr w y)
    (b : p.Blocked G x y) : p.Except G (fun v => v≠w) x y := by
  by_cases a : p.Apart x y
  · rcases b with hn | ⟨v,⟨hx,hy⟩|⟨hx,hy⟩⟩ | ⟨v,hv⟩
    · exact False.elim (hn a)
    · exact .inr (.inl ⟨v,fun e => nx (e ▸ hx),a.1,a.2,hx.f,hy⟩)
    · exact .inr (.inl ⟨v,fun e => ny (e ▸ hx),a.1,a.2,hy,hx.f⟩)
    · refine .inr (.inr ⟨v,?_,a,hv⟩)
      intro e
      rcases hv with h|h|h
      · exact (cand h.2).1.2 (show p.P.Adj (p.label v) (p.label y) from e.symm ▸ fy).symm
      · exact (cand h.2).1.2 (show p.P.Adj (p.label v) (p.label x) from e.symm ▸ fx).symm
      · exact (cand h.2).1.2 (show p.P.Adj (p.label v) (p.label y) from e.symm ▸ fy).symm
  · exact .inl a

lemma large_dense (hq : Scale.Wide q) (mix : p.Mixed G (Scale.h q))
    (few : (pairs X X (fun x y => ¬p.Blocked G x y):ℝ) ≤
      (Scale.t q:ℝ)^2 / (q:ℝ)^(Scale.gamma/2))
    (sub : Y ⊆ X) (size : Scale.t q ≤ 4*R₀*Y.card) (Z : V → Prop) (small : p.Small Z Y)
    (cover : ∀ x ∈ Y, ∀ y ∈ Y, p.Blocked G x y → p.Except G Z x y) : False := by
  have hy := hq.enough size
  have hp := (Scale.h_pos (by have := hq.1;omega : 64 ≤ q)).trans_le hy
  let k := pairs Y Y (fun x y => ¬p.Blocked G x y)
  let j := pairs Y Y (p.Blocked G)
  have sub_pairs (R : U → U → Prop) : pairs Y Y R ≤ pairs X X R := by
    apply card_le_card
    intro z hz
    obtain ⟨h'₁,h'₂⟩ := mem_filter.mp hz
    obtain ⟨a,b⟩ := mem_product.mp h'₁
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sub a,sub b⟩,h'₂⟩
  have hc : k ≤ pairs X X (fun x y => ¬p.Blocked G x y) := sub_pairs _
  have htotal : j+k=Y.card*Y.card := by
    have he := card_filter_add_card_filter_not (s:=Y ×ˢ Y) (fun z => p.Blocked G z.1 z.2)
    apply Eq.trans _ (he.trans (card_product _ _))
    unfold j k pairs
    congr 2
    ext z; simp
  have hlow : 2*k ≤ Y.card*Y.card :=
    hq.uncrowded size ((Nat.cast_le.mpr hc).trans few)
  have hhi : 20*j ≤ Y.card*Y.card :=
    (Nat.mul_le_mul_left 20 (pairs.mono cover)).trans (mix _ _ _ hy hy small small)
  have hnn := Nat.mul_pos hp hp
  omega

variable [Fintype U] [Fintype V]

lemma Profile.concentrate (s : p.Profile q) (hq : Scale.Wide q) (mix : p.Mixed G (Scale.h q))
    (cand : ∀ ⦃x y⦄, G.Adj x y → p.Candidate x y)
    (size : Scale.t q ≤ 3 * X.card)
    (few : (pairs X X (fun x y => ¬p.Blocked G x y):ℝ) ≤
      (Scale.t q:ℝ)^2 / (q:ℝ)^(Scale.gamma/2)) :
    ∃ w, Scale.t q ≤ 12*R₀ * (X.filter (p.Nbr w)).card := by
  have h₁ : ¬p.Small (fun _ => True) X := by
    intro hs
    exact large_dense hq mix few (Subset.refl _) (size.trans
      (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4*R₀))) _ hs (fun _ _ _ _ => Blocked.except)
  unfold Small at h₁
  push Not at h₁
  obtain ⟨w,_,hw⟩ := h₁
  refine ⟨w,?_⟩
  by_contra! hn
  let D := X.filter (p.F w)
  let S := D.filter fun x => ¬p.Nbr w x
  have ht : (D.filter (p.Nbr w)).card + S.card = D.card := card_filter_add_card_filter_not _
  have hd : (D.filter (p.Nbr w)).card ≤ (X.filter (p.Nbr w)).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have hsize : Scale.t q ≤ 4*R₀*S.card := by
    change X.card < R₀ * D.card at hw
    unfold R₀ at hn hw ⊢
    omega
  have hs : S ⊆ X := (filter_subset _ _).trans (filter_subset _ _)
  have hx : ∀ x ∈ S, p.F w x := fun _ h => (mem_filter.mp (mem_filter.mp h).1).2
  refine large_dense hq mix few hs hsize _ (s.rare hq.1 (hq.enough hsize) hx) ?_
  exact fun x ex y ey => away_except cand (hx x ex) (hx y ey)
    (mem_filter.mp ex).2 (mem_filter.mp ey).2

theorem concentration : ∀ᶠ q : ℕ in atTop,
    ∀ (U V : Type) [Fintype U] [Fintype V] (p : Frame U V) (G : SimpleGraph U) (X : Finset U),
    p.Profile q → p.Mixed G (Scale.h q) → (∀ ⦃x y⦄, G.Adj x y → p.Candidate x y) →
    Scale.t q ≤ 3 * X.card →
    (pairs X X (fun x y => ¬p.Blocked G x y):ℝ) ≤
      (Scale.t q:ℝ)^2 / (q:ℝ)^(Scale.gamma/2) →
    ∃ w, Scale.t q ≤ 12*R₀ * (X.filter (p.Nbr w)).card := by
  filter_upwards [Scale.wide_eventually] with q hq U V _ _ p G X s
  exact s.concentrate hq

end Frame
end
end PL567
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
  intro a b x y z ab xa xb ya yb ne xz yz
  exact (h (a:=σ a) (b:=σ b) (x:=σ x) (y:=σ y) (z:=σ z)
    ab xa xb ya yb (σ.injective.ne ne) xz yz).imp (fun e => σ.injective e) (fun e => σ.injective e)

lemma Blocks.reindex (h : Blocks G O) (σ : Equiv.Perm U) :
    Blocks (G.comap σ) (fun x y => O (σ x) (σ y)) := by
  constructor
  · rintro x y ne ⟨z,xz,yz⟩
    exact h.pair (σ.injective.ne ne) ⟨σ z,xz,yz⟩
  · rintro x y ne ⟨z,xz,yz⟩
    exact h.path (σ.injective.ne ne) ⟨σ z,xz,yz.reindex⟩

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
namespace PL567.Lift
open Finset
open scoped Classical

theorem profile {S K V : Type} [Field K] [CharP K 2] [Fintype K] [Fintype S] [Fintype V]
    {q D₀ : ℕ} {A : Finset (S ↪ V)} {G : SimpleGraph S} {β : K}
    (hg : Geo.Good β) (hA : Clean (fun i : A => i.val))
    (hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v) (η : A → Draw S K)
    (hK : Fintype.card K = q) (hS : Fintype.card S = q) (size : RandomBlock.Size q D₀)
    (good : RandomBlock.Good q D₀ A) :
    (frame β (fun i : A => i.val) G η hg hA hs).Profile q := by
  exact ⟨fiber hK,good.degree_bound size hS,
    fun _ _ h => good.common_bound hS h,fun _ _ h he => good.transfer size hS h he,per hK⟩

theorem card_vertex {K V : Type} [Fintype K] [Fintype V] {q : ℕ}
    (hK : Fintype.card K = q) (hV : Fintype.card V = Scale.n q) :
    Fintype.card (V × Addr K) = Scale.N q := by
  rw [Fintype.card_prod,hV,card_addr hK,Scale.N]

end PL567.Lift
end

section
/- Connecting the lifted geometric construction to the probabilistic
   choice of clean blocks and supplements. -/
namespace PL567.Lift
open Finset Filter RandomBlock
open scoped Classical
noncomputable section

variable {q D₀ : ℕ} {S V K : Type} [Fintype S] [Fintype V] [Field K] [CharP K 2] [Fintype K]

def play (β : K) (G : SimpleGraph S) (W : ReadySample S V q D₀) (η : W.val → Draw S K)
    (hg : Geo.Good β) (hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v) : Frame (V × Addr K) V :=
  frame β (fun i : W.val => i.val) G η hg (Sound.block W.property.1) hs

theorem play_profile (β : K) (G : SimpleGraph S) (W : ReadySample S V q D₀) (η : W.val → Draw S K)
    (hg : Geo.Good β) (hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v) (hS : Fintype.card S = q)
    (hK : Fintype.card K = q) (size : Size q D₀) :
    (play β G W η hg hs).Profile q :=
  profile hg (Sound.block W.property.1) hs η hK hS size W.property.1

theorem play_base_mix (β : K) (G : SimpleGraph S) (W : ReadySample S V q D₀) (η : W.val → Draw S K)
    (hg : Geo.Good β) (hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v) (hS : Fintype.card S = q)
    (hK : Fintype.card K = q) (size : Size q D₀) (hq : 10^12 ≤ q) :
    (play β G W η hg hs).Mixed ⊥ (Scale.h q) :=
  (play_profile β G W η hg hs hS hK size).base_mix hq (Frame.no_fork W.property.2)

def board (β : K) (G : SimpleGraph S) (W : ReadySample S V q D₀) (η : W.val → Draw S K)
    (z : Finset (Sym2 (V × Addr K))) (hg : Geo.Good β) (hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v) :
    Board (V × Addr K) V where
  p := play β G W η hg hs
  B := (play β G W η hg hs).B z
  H := stars β (fun i : W.val => i.val) η
  J O := Copies (atlas β (fun i : W.val => i.val) η) G
    (fun i => allowed η i ∧ Keep (atlas β (fun i : W.val => i.val) η) O i)

end
noncomputable section

theorem board_ok :
    ∀ᶠ q : ℕ in atTop, ∀ {D₀ : ℕ} {S K V : Type} [Fintype S] [Field K] [CharP K 2]
      [Fintype K] [Fintype V] [DecidableEq (V × Addr K)]
      (β : K) (G : SimpleGraph S) (W : ReadySample S V q D₀) (η : W.val → Draw S K)
      (z : Finset (Sym2 (V × Addr K))) (hg : Geo.Good β) (hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v),
      Fintype.card S = q → Fintype.card K = q → Fintype.card V = Scale.n q →
      (∃ e : ℕ, q = 2^e) → Size q D₀ → Safe G → SeedCap G q D₀ →
      Stats β (fun i : W.val => i.val) G η q D₀ → (play β G W η hg hs).Legal q z →
      (board β G W η z hg hs).Ok q D₀ := by
  filter_upwards [eventually_ge_atTop (10^12),sparse R₀ (by decide)] with q hq sp
  intro D₀ S K V _ _ _ _ _ _ β G W η z hg hs hS hK hV hp size safe cap stats legal
  obtain ⟨e,he⟩ := hp
  let b := board β G W η z hg hs
  let A := fun i : W.val => i.val
  have hA : Clean A := Sound.block W.property.1
  have hc := clean hg hA η
  have hp := play_profile β G W η hg hs hS hK size
  have hm := hp.legal_mix hq (Frame.no_fork W.property.2) legal
  have hsup := legal.supp
  have hsafe : Safe (play β G W η hg hs).J := hc.safe safe
  refine ⟨hp,hm.1,fun x y h => h.1,stars_spec hA stats hK hV hS,
    hm.2,hsup.safe hsafe,hsup,?_,?_⟩
  · intro O
    exact hc.retains (O:=O) (B':=b.trim O) hsup (fun _ _ h => h.1) (fun _ _ h => h.2.1)
  · intro c ρ hclean hpass w T hn hi
    apply sp e he hK (B := b.B) hg hA hs (lt_of_lt_of_le (by decide : 0 < 2) size.degree)
      cap stats hclean hpass w T hn
    · exact fun x hx y hy h => hi x hx y hy (.inl h)
    · intro x hx y hy h
      by_contra ho
      have hn' : ¬ c.O (ρ y) (ρ x) := fun hc' => ho (Frame.Blocked.symm hc')
      exact hi x hx y hy (.inr ⟨h,ho,hn'⟩)

end
end PL567.Lift
end

section
/- Combining the seed and the auxiliary field on a common sequence. -/
namespace PL567
open Finset Filter
open scoped Classical
noncomputable section

private theorem cap_convert (T : ℕ) (ht : 64 ≤ T) :
    12 * (T:ℝ)^46 ≤ 24 * (T:ℝ)^48 * (2*(T:ℝ)^144)^((-1:ℝ)/72) := by
  have hp : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have h₂ : (2:ℝ)^((1:ℝ)/72) ≤ 2 := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1:ℝ)/72 ≤ 1))
    rw [Real.rpow_one]
  have h : (2*(T:ℝ)^144)^((1:ℝ)/72) ≤ 2*(T:ℝ)^2 := by
    rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_natCast_mul hp.le,
        show (↑(144:ℕ):ℝ)*(1/72) = ↑(2:ℕ) by norm_num,Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  rw [neg_div,Real.rpow_neg (by positivity),←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  exact le_of_eq (by ring)

private theorem seed_size (T : ℕ) (ht : 64 ≤ T) :
    RandomBlock.Size (2*T^144) (T^48) := by
  have hp : 0 < T := by omega
  have h₁ : T ≤ T^48 := Nat.le_self_pow (by decide) _
  have h₂ : T^48 ≤ T^144 := Nat.pow_le_pow_right hp (by decide)
  exact ⟨by omega,by omega,by omega⟩

theorem seed :
    ∀ᶠ j : ℕ in atTop,
    let q := 2 * (2^j : ℕ)^144
    let D₀ := (2^j : ℕ)^48
    ∃ (S : Type) (_ : Fintype S) (G : SimpleGraph S), Fintype.card S = q ∧ Safe G ∧
      (∀ ⦃u v⦄, D G u v → ¬G.Adj u v) ∧
      (∀ s, D₀ ≤ (univ.filter (G.Adj s)).card) ∧
      (∀ s, (univ.filter (G.Adj s)).card ≤ 2*D₀) ∧
      Lift.SeedCap G q D₀ ∧ RandomBlock.Size q D₀ := by
  filter_upwards [eventually_ge_atTop 6] with j hj
  let T := (2:ℕ)^j
  have ht : 64 ≤ T := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  obtain ⟨S,t,G,hc,hg,hn,hdeg,hind⟩ := Seed.exists_seed T ht ⟨j,rfl⟩
  have hd (s : S) : T^48 ≤ (univ.filter (G.Adj s)).card ∧
      (univ.filter (G.Adj s)).card ≤ 2*T^48 := by
    have hset : (↑(univ.filter (G.Adj s)) : Set S) = G.neighborSet s := by
      ext y
      simp
    rw [←Set.ncard_coe_finset,hset]
    exact hdeg s
  refine ⟨S,t,G,hc,hg,hn,fun s => (hd s).1,fun s => (hd s).2,
    ⟨fun s => (hd s).2,?_⟩,seed_size T ht⟩
  intro s A ha he
  apply le_trans (Nat.cast_le.mpr (hind s A ha he))
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  simpa only [T,Nat.cast_pow,Nat.cast_ofNat] using cap_convert T ht

/-- It suffices to construct the final graph at all sufficiently large
    dyadic field sizes and all seeds meeting the local constraints. -/
theorem scenario (build : ∀ᶠ q : ℕ in atTop, ∀ (D₀ : ℕ) (S K : Type)
    [Fintype S] [Field K] [Fintype K] [CharP K 2] [Nonempty (S ≃ K)]
    (G : SimpleGraph S) (β : K), Fintype.card S = q → Fintype.card K = q →
    Geo.Good β → Safe G → (∀ ⦃u v⦄, D G u v → ¬G.Adj u v) →
    (∀ s, D₀ ≤ (univ.filter (G.Adj s)).card) →
    (∀ s, (univ.filter (G.Adj s)).card ≤ 2*D₀) →
    Lift.SeedCap G q D₀ → RandomBlock.Size q D₀ → (∃ e : ℕ, q = 2^e) →
    ∃ (U : Type) (_ : Fintype U) (R : SimpleGraph U),
      Fintype.card U = Scale.N q ∧ Safe R ∧ Sparse R (Scale.t q)) : Supply := by
  intro C
  obtain ⟨j,hj,hgap,hb⟩ := (seed.and ((Scale.seed_gap C).and
    (Scale.seed_atTop.eventually build))).exists
  obtain ⟨S,t,G,hc,hg,hn,hlo,hhi,hcap,hsize⟩ := hj
  let q := 2*(2^j : ℕ)^144
  let e := 144*j+1
  have hq : q = 2^e := by
    unfold q e
    rw [pow_succ' 2 (144*j),←pow_mul,Nat.mul_comm j]
  let K := GaloisField 2 e
  let _ : Fintype K := Fintype.ofFinite _
  have hk : Fintype.card K = q := by
    rw [←Nat.card_eq_fintype_card,hq]
    exact GaloisField.card 2 e (Nat.succ_ne_zero _)
  let _ : Nonempty (S ≃ K) := Fintype.card_eq.mp (hc.trans hk.symm)
  obtain ⟨β,hβ⟩ := Geo.good_exists K
  obtain ⟨U,tu,R,hu,hs,hsp⟩ := hb _ S K G β hc hk hβ hg hn hlo hhi hcap hsize ⟨e,hq⟩
  exact ⟨U,tu,R,Scale.t q,hgap.1,lt_of_lt_of_eq hgap.2 hu.symm,hs,hsp⟩

end
end PL567
end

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

section
/- P. Liu, Erdős 567, Lemma 6.2. Passage from a vertex set to its label
   targets, and a union bound using padded enumerations of nonempty sets. -/
namespace PL567
open Finset Scale RandomBlock
open scoped Classical
noncomputable section

theorem Law.P_nonempty_sets {A U : Type} [Fintype A] [Fintype U]
    (L : Law A) (E : Finset U → A → Prop) (f : Finset U → Prop)
    (m : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ T : Finset U, T.card ≤ m → f T → L.P (E T) ≤ b) :
    L.P (fun t => ∃ T : Finset U, T.Nonempty ∧ T.card ≤ m ∧ f T ∧ E T t) ≤
      (Fintype.card U:ℝ)^m * b := by
  let F := fun g : Fin m → U => fun t => f (univ.image g) ∧ E (univ.image g) t
  have hp : ∀ g, L.P (F g) ≤ b := by
    intro g
    by_cases hf : f (univ.image g)
    · exact le_trans (Law.P_mono fun t ht => ht.2)
        (h _ (card_image_le.trans (by simp)) hf)
    · exact le_trans (Law.P_mono (G:=fun _ => False) fun t ht => hf ht.1) ((Law.P_false _).le.trans hb)
  refine le_trans (Law.P_mono ?_) ((L.P_const F hp).trans (by simp))
  rintro t ⟨T,hn,hm,hf,ht⟩
  have : Nonempty T := hn.to_subtype
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α:=T) (β:=Fin m) (by simpa using hm)
  let g : Fin m → U := fun i => (Function.invFun e i).val
  have he : univ.image g = T := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (Function.invFun e i).property
    · intro x hx
      let a : T := ⟨x,hx⟩
      refine mem_image.mpr ⟨e a,mem_univ _,?_⟩
      unfold g
      rw [Function.leftInverse_invFun e.injective a]
  exact ⟨g,by simpa only [F,he] using And.intro hf ht⟩

namespace Lift
variable {S K V : Type} [Field K] [Fintype S] [Fintype K] [Fintype V] {q D : ℕ}

omit [Field K] [Fintype K] in
theorem targets_card (T : Finset (V × Addr K)) (O : (V × Addr K) → (V × Addr K) → Prop)
    (σ : Equiv.Perm (V × Addr K)) (inj : Set.InjOn Prod.fst (T : Set (V × Addr K))) :
    (targets T O σ).card = pairs T T (fun x y => ¬ O (σ x) (σ y)) := by
  unfold targets pairs
  rw [card_image_iff.mpr]
  · congr 1
    ext p
    simp
  · intro x hx y hy eq
    obtain ⟨hx₁,hx₂⟩ := mem_product.mp (mem_filter.mp hx).1
    obtain ⟨hy₁,hy₂⟩ := mem_product.mp (mem_filter.mp hy).1
    have h₁ : x.1.1 = y.1.1 := (Prod.mk.inj eq).1
    have h₂ : x.2.1 = y.2.1 := (Prod.mk.inj eq).2
    exact Prod.ext (inj hx₁ hy₁ h₁) (inj hx₂ hy₂ h₂)

omit [Field K] [Fintype K] in
theorem target_law (G : SimpleGraph S) (T : Finset (V × Addr K))
    (O : (V × Addr K) → (V × Addr K) → Prop) (σ : Equiv.Perm (V × Addr K))
    (size : Size q D) (hs : Fintype.card S = q) (hv : Fintype.card V = n q)
    (hd : ∀ u, D ≤ (univ.filter (G.Adj u)).card)
    (hT : T.card ≤ t q) (inj : Set.InjOn Prod.fst (T : Set (V × Addr K)))
    (refl : ∀ x, O x x)
    (many : Position.u q ≤ (pairs T T (fun x y => ¬O (σ x) (σ y)):ℝ)) :
    cond (trials S V) (prob S V q D) (bad S V)
      (fun W => ¬ Position.u q * d q / (8*(n q:ℝ)) ≤
        ((W ∩ target G (T.image Prod.fst) (targets T O σ)).card:ℝ)) ≤
      Real.exp (-(Position.u q * d q) / (64 * (n q:ℝ))) := by
  let P := targets T O σ
  have hL : (T.image Prod.fst).card ≤ t q := card_image_le.trans hT
  have hp : ∀ e ∈ P, e.1 ∈ T.image Prod.fst ∧ e.2 ∈ T.image Prod.fst := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    exact ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
  have hn : ∀ e ∈ P, e.1 ≠ e.2 := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    intro heq
    have h := inj hx hy heq
    have ho : ¬ O (σ p.1) (σ p.2) := (mem_filter.mp hp).2
    exact ho (h.symm ▸ refl (σ p.2))
  rw [←targets_card T O σ inj] at many
  have hm := mul_le_mul_of_nonneg_right many (show 0 ≤ d q by unfold d; positivity)
  have hu : Valid (prob S V q D) := (size.rates hs hv).valid
  refine le_trans ?_ ((size.target_tail hs hv hd hL hp hn).trans (Real.exp_le_exp.mpr ?_))
  · unfold cond
    refine div_le_div_of_nonneg_right (pr_mono hu ?_) (pr_nn hu _ _)
    intro W _ he
    exact ⟨(not_le.mp he.1).trans_le (div_le_div_of_nonneg_right hm (by positivity)),he.2⟩
  · exact div_le_div_of_nonneg_right (neg_le_neg hm) (by positivity)

end Lift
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
  {η : W.val → Draw S K // Stats β (fun i : W.val => i.val) G η q D}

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
/- The two-stage measure before sampling the independent supplemental edges.
   Its support is restricted to draws with all local geometric estimates.
   The loss at each conditioning step is at most a factor of two. -/
namespace PL567.Lift
open Finset Scale RandomBlock Filter
open scoped Classical
noncomputable section

variable {S K V : Type} [Field K] [Fintype S] [Fintype K] [Fintype V]
  {q D₀ : ℕ}

abbrev Stage (V : Type) [Fintype V] (β : K) (G : SimpleGraph S) (q D₀ : ℕ) :=
  Σ W : ReadySample S V q D₀, GoodDraws β G W

def stageJ (β : K) (G : SimpleGraph S) (i : Stage V β G q D₀)
    (O : (V × Addr K) → (V × Addr K) → Prop) :=
  Copies (atlas β (fun j : i.1.val => j.val) i.2.val) G
    (fun k => allowed i.2.val k ∧ Keep (atlas β (fun j : i.1.val => j.val) i.2.val) O k)

variable [CharP K 2] [Nonempty (S ≃ K)]

theorem win_probability (β : K) (G : SimpleGraph S)
    (hg : Geo.Good β) (hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v)
    (size : Size q D₀) (hS : Fintype.card S = q) (hK : Fintype.card K = q)
    (hV : Fintype.card V = n q) (hd : ∀ u, D₀ ≤ (univ.filter (G.Adj u)).card)
    (hε : eps q ≤ 1/1000) (hb : 1000 * blockConst K₁ K₂ ≤ (q:ℝ))
    (second : ∀ W : ReadySample S V q D₀, Law (GoodDraws β G W))
    (hsecond : ∀ (W : ReadySample S V q D₀) (F : (W.val → Draw S K) → Prop),
      (second W).P (fun η => F η.val) ≤
      2 * (Law.pi fun _ : W.val => random S K q (by have := size.seed; omega)).P F)
    (small : (N q:ℝ)^(t q) * (Real.exp (-(Position.u q * d q)/(64*(n q:ℝ))) +
      Real.exp (-(Position.u q * d q)/(8*(n q:ℝ)) * Position.hit q)) ≤ 1/100)
    (c : Board (V × Addr K) V) (σ : Equiv.Perm (V × Addr K)) :
    ((base size hS hV hε hb).bind second).P (fun i =>
      Position.Thin (play β G i.1 i.2.val hg hs).label c.O q σ ∧
      ¬(play β G i.1 i.2.val hg hs).Wins c.p c.B (stageJ β G i (c.against σ)) q σ) ≤ 1/10 := by
  let μ := (base size hS hV hε hb).bind second
  by_cases thin : Position.Thin Prod.fst c.O q σ
  · have reflO (x) : c.O x x := Or.inl (fun e => e.1 rfl)
    have sym : ∀ ⦃x y⦄, c.O x y → c.O y x := fun _ _ => Frame.Blocked.symm
    refine le_trans (Law.P_mono (D:=μ) ?_)
      (A_bound β G c.O σ size hS hK hV hd hε hb second hsecond reflO sym thin small)
    intro i fail
    by_contra hn
    apply fail.2
    intro T ht inj none
    exact le_of_not_gt (fun h => hn ⟨T,ht,inj,none,h⟩)
  · refine le_trans (Law.P_mono (D:=μ) (G:=fun _ => False) ?_) ?_
    · intro i e
      exact thin e.1
    · rw [Law.P_false]
      norm_num

end
end PL567.Lift
end

section
/- Joining the first two stages, then sampling supplements and placing
   an independent pair of boards. The labels and cell parameters remain
   abstract until the final choice of the vertex type. -/
namespace PL567.Lift
open Finset Scale RandomBlock Filter
open scoped Classical Topology
noncomputable section

def Valid : Prop := ∀ {S K V : Type} [Field K] [Fintype S] [Fintype K]
    [Fintype V] [Nonempty (S ≃ K)] {G : SimpleGraph S} {q D₀ : ℕ} {U : Finset (S ↪ V)}
    (β : K) (_ : Size q D₀) (he : 1 ≤ q), Fintype.card S = q → Fintype.card K = q →
    Fintype.card V = n q → Good q D₀ U →
    (∀ z, (univ.filter (G.Adj z)).card ≤ 2*D₀) → 1000 ≤ q →
    (Law.pi fun _ : U => random S K q he).P
      (fun η => ¬ Stats β (fun i : U => i.val) G η q D₀) ≤ 1/2

private lemma tends {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) :
    ∀ᶠ q : ℕ in atTop, f q ≤ 1/1000 :=
  (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1000))).mono fun _ u => le_of_lt u

theorem provide (valid : Valid) : ∀ᶠ q : ℕ in atTop,
    ∀ {D₀ : ℕ} {S K V : Type} [Fintype S] [Field K] [Fintype K] [CharP K 2]
      [Nonempty (S ≃ K)] [Fintype V] (G : SimpleGraph S) (β : K),
    Fintype.card S = q → Fintype.card K = q → Fintype.card V = n q →
    Geo.Good β → Safe G → (∀ ⦃u v⦄, D G u v → ¬G.Adj u v) →
    (∀ s, D₀ ≤ (univ.filter (G.Adj s)).card) →
    (∀ s, (univ.filter (G.Adj s)).card ≤ 2*D₀) →
    SeedCap G q D₀ → Size q D₀ → (∃ e : ℕ, q = 2^e) →
    ∃ R : SimpleGraph (V × Addr K), Safe R ∧ Sparse R (t q) := by
  have eps_small := tends eps_zero
  filter_upwards [Board.upgrade,board_ok,Position.target_small,crowd_budget,eps_small,
    eventually_ge_atTop (10^12)] with q upgrade ok small pay hε hq
  intro D₀ S K V _ _ _ _ _ _ G β hS hK hV hg safe hs hd deg cap size power
  have he : 1 ≤ q := by omega
  have hfail (W : ReadySample S V q D₀) :=
    valid β size he hS hK hV W.property.1 deg (by omega)
  let second := fun W : ReadySample S V q D₀ =>
    (Law.pi fun _ : W.val => random S K q he).select
      (fun η => Stats β (fun i : W.val => i.val) G η q D₀) (hfail W)
  have hsecond (W : ReadySample S V q D₀) (F : (W.val → Draw S K) → Prop) :
      (second W).P (fun η => F η.val) ≤
      2 * (Law.pi fun _ : W.val => random S K q he).P F :=
    (Law.pi fun _ : W.val => random S K q he).P_select _ (hfail W) F
  let μ : Law (Stage V β G q D₀) := (base size hS hV hε pay.1).bind second
  let p := fun i : Stage V β G q D₀ => play β G i.1 i.2.val hg hs
  let J := fun i : Stage V β G q D₀ => stageJ β G i
  let b := fun (i : Stage V β G q D₀) (z : (p i).Extra q) => board β G i.1 i.2.val z.val hg hs
  refine upgrade μ p J b D₀ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    hq (card_vertex hK hV) pay.2 ?_ ?_ hV (le_trans (by decide : 1 ≤ 2) size.degree)
    size.max ?_ ?_
  · intro i
    exact play_profile β G i.1 i.2.val hg hs hS hK size
  · intro i
    exact play_base_mix β G i.1 i.2.val hg hs hS hK size hq
  · intro i z
    exact ok β G i.1 i.2.val z.val hg hs hS hK hV power size safe cap i.2.property z.property
  · intro c σ
    exact win_probability β G hg hs size hS hK hV hd hε pay.1 second hsecond small c σ

theorem supply (valid : Valid) : Supply := by
  apply scenario
  filter_upwards [provide valid] with q found
  intro D₀ S K _ _ _ _ _ G β hS hK hg safe hs hd deg cap size power
  have hv := Fintype.card_fin (n q)
  obtain ⟨R,ha,hb⟩ := found G β hS hK hv hg safe hs hd deg cap size power
  exact ⟨_,_,R,card_vertex hK hv,ha,hb⟩

end
end PL567.Lift
end
