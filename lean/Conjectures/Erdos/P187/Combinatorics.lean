import Conjectures.Erdos.P187.Geometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

section
namespace MultiScale187.Incidence
open Finset
variable {V E : Type*} [DecidableEq V]

def star (F : Finset E) (vars : E → Finset V) (x : V) : Finset E :=
  F.filter (fun e => x ∈ vars e)

theorem erase_many (M : Finset V → ℝ) (hM : ∀ s, 0 ≤ M s) {c : ℝ} (hc : 1 ≤ c)
    {S : Finset V} (ih : ∀ t ⊆ S, ∀ x ∈ t, M (t.erase x) ≤ c*M t) (T : Finset V) :
    M (S \ T) ≤ c^T.card*M S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx h =>
    rw [sdiff_insert,card_insert_of_notMem hx,pow_succ',mul_assoc]
    have h1 : M ((S \ T).erase x) ≤ c*M (S \ T) := by
      by_cases hx' : x ∈ S \ T
      · exact ih _ sdiff_subset _ hx'
      · rw [erase_eq_of_notMem hx']
        exact le_mul_of_one_le_left (hM _) hc
    exact h1.trans (mul_le_mul_of_nonneg_left h (by linarith only [hc]))

/-- A deletion-recurrence version of the variable local lemma, with no
supremum on the size or degree of an event. -/
theorem positive (M : Finset V → ℝ) (hM : ∀ s, 0 ≤ M s) (h0 : 0 < M ∅)
    (F : Finset E) (vars : E → Finset V) (p : E → ℝ)
    (hp : ∀ e ∈ F, 0 ≤ p e) {c : ℝ} (hc : 1 ≤ c)
    (hstar : ∀ x, c * ∑ e ∈ star F vars x, p e * c^(vars e).card ≤ c-1)
    (hloss : ∀ s, ∀ x ∈ s, M (s.erase x) - M s ≤ ∑ e ∈ star F vars x, p e * M (s \ vars e)) :
    ∀ s, 0 < M s := by
  have hc' : 0 < c := by linarith only [hc]
  have grow : ∀ s, ∀ x ∈ s, M (s.erase x) ≤ c*M s := by
    intro s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro x hx
      have hmany (T : Finset V) (ht : x ∈ T) : M (s \ T) ≤ c^T.card * M (s.erase x) := by
        have eq : s \ T = s.erase x \ T := by
          ext y
          simp only [mem_sdiff,mem_erase]
          exact ⟨fun h => ⟨⟨fun heq => h.2 (heq ▸ ht),h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
        rw [eq]
        exact erase_many M hM hc (fun _ h => ih _ (Finset.ssubset_of_subset_of_ssubset h (erase_ssubset hx))) T
      have hx' := hloss s x hx
      have hb : M (s.erase x) - M s ≤
          (∑ e ∈ star F vars x, p e * c^(vars e).card) * M (s.erase x) := by
        apply hx'.trans
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro e he
        have hh := mem_filter.mp he
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hmany (vars e) hh.2) (hp _ hh.1)
      have hd := mul_le_mul_of_nonneg_left hb hc'.le
      have ht := mul_le_mul_of_nonneg_right (hstar x) (hM (s.erase x))
      linarith only [hd,ht]
  intro s
  induction s using Finset.induction_on with
  | empty => exact h0
  | @insert x t hx ih =>
    have hh := grow (insert x t) x (mem_insert_self _ _)
    rw [erase_insert hx] at hh
    exact pos_of_mul_pos_right (ih.trans_le hh) hc'.le
end MultiScale187.Incidence
end

section
namespace MultiScale187.Incidence
open Finset
variable {V E A : Type*} [DecidableEq V] [Fintype V] [Fintype A] [Nonempty A]

def Local (T : Finset V) (P : Finset (V → A)) : Prop :=
  ∀ f g : V → A, (∀ i ∈ T, f i = g i) → f ∈ P → g ∈ P

def swap (T : Finset V) (z : (V → A) × (V → A)) : (V → A) × (V → A) :=
  (fun i => if i ∈ T then z.1 i else z.2 i,fun i => if i ∈ T then z.2 i else z.1 i)

omit [Fintype V] [Fintype A] [Nonempty A] in
theorem swap_inv (T : Finset V) : Function.Involutive (swap (A:=A) T) := by
  intro z
  ext i <;> by_cases h : i ∈ T <;> simp [swap,h]

theorem independent [DecidableEq A] {S T : Finset V} {P Q : Finset (V → A)}
    (hp : Local T P) (hq : Local (S \ T) Q) :
    (P ∩ Q).card * Fintype.card (V → A) ≤ P.card * Q.card := by
  rw [← Finset.card_univ,← Finset.card_product,← Finset.card_product]
  apply Finset.card_le_card_of_injOn (swap T) _ (swap_inv T).injective.injOn
  intro z hz
  obtain ⟨h,h'⟩ := mem_inter.mp (mem_product.mp hz).1
  exact mem_product.mpr ⟨hp _ _ (fun i hi => by simp [swap,hi]) h,
    hq _ _ (fun i hi => by simp [swap,(mem_sdiff.mp hi).2]) h'⟩

noncomputable def avoid (F : Finset E) (vars : E → Finset V) (bad : E → Finset (V → A))
    (S : Finset V) : Finset (V → A) := by
  classical
  exact univ.filter (fun f => ∀ e ∈ F, vars e ⊆ S → f ∉ bad e)

omit [Nonempty A] in
theorem mem_avoid {F : Finset E} {vars : E → Finset V} {bad : E → Finset (V → A)}
    {S : Finset V} {f : V → A} :
    f ∈ avoid F vars bad S ↔ ∀ e ∈ F, vars e ⊆ S → f ∉ bad e := by
  classical
  simp [avoid]

theorem local_avoid {F : Finset E} {vars : E → Finset V} {bad : E → Finset (V → A)}
    (hb : ∀ e ∈ F, Local (vars e) (bad e)) (S : Finset V) :
    Local S (avoid F vars bad S) := by
  intro f g he hf
  rw [mem_avoid] at hf ⊢
  intro e he' hs hg
  exact hf e he' hs (hb e he' _ _ (fun i hi => (he i (hs hi)).symm) hg)

/-- Finite variable local lemma for any uniform finite alphabet. A rare bit
can be represented by one distinguished letter in a large alphabet. -/
theorem avoid_all (F : Finset E) (vars : E → Finset V) (bad : E → Finset (V → A))
    (hne : ∀ e ∈ F, (vars e).Nonempty)
    (hb : ∀ e ∈ F, Local (vars e) (bad e)) (p : E → ℝ)
    (hp : ∀ e ∈ F, 0 ≤ p e)
    (hprob : ∀ e ∈ F, ((bad e).card:ℝ) ≤ p e * Fintype.card (V → A))
    {c : ℝ} (hc : 1 ≤ c)
    (hstar : ∀ x, c * ∑ e ∈ star F vars x, p e * c^(vars e).card ≤ c-1) :
    ∃ f : V → A, ∀ e ∈ F, f ∉ bad e := by
  classical
  let G := avoid F vars bad
  have hn : (0:ℝ) < Fintype.card (V → A) := by exact_mod_cast Fintype.card_pos
  have h0 : (0:ℝ) < (G ∅).card := by
    have heq : G ∅ = univ := by
      ext f
      simp only [mem_univ,iff_true]
      apply mem_avoid.mpr
      intro e he hs
      obtain ⟨i,hi⟩ := hne e he
      exact (notMem_empty i (hs hi)).elim
    rwa [heq,card_univ]
  have loss (S : Finset V) (x : V) (_hx : x ∈ S) : ((G (S.erase x)).card:ℝ) - (G S).card ≤
      ∑ e ∈ star F vars x, p e * (G (S \ vars e)).card := by
    have hsub : G S ⊆ G (S.erase x) := fun _ hf =>
      mem_avoid.mpr (fun e he hs => mem_avoid.mp hf e he (hs.trans (erase_subset _ _)))
    have hu : G (S.erase x) \ G S ⊆
        (star F vars x).biUnion (fun e => bad e ∩ G (S \ vars e)) := by
      intro f hf
      obtain ⟨hf1,hf2⟩ := mem_sdiff.mp hf
      have hh := mem_avoid.mp hf1
      change f ∉ avoid F vars bad S at hf2
      rw [mem_avoid] at hf2
      push Not at hf2
      obtain ⟨e,he,hs,hbad⟩ := hf2
      have hx : x ∈ vars e := by
        by_contra h
        exact hh e he (fun i hi => mem_erase.mpr ⟨fun hi' => h (hi' ▸ hi), hs hi⟩) hbad
      refine mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,hx⟩,mem_inter.mpr ⟨hbad,?_⟩⟩
      apply mem_avoid.mpr
      intro e' he' ht
      apply hh e' he'
      intro i hi
      obtain ⟨h1,h2⟩ := mem_sdiff.mp (ht hi)
      exact mem_erase.mpr ⟨fun heq => h2 (heq ▸ hx),h1⟩
    have hk := card_sdiff_add_card_eq_card hsub
    have hkc : ((G (S.erase x)).card:ℝ) - (G S).card = (G (S.erase x) \ G S).card := by
      exact sub_eq_iff_eq_add.mpr (by exact_mod_cast hk.symm)
    rw [hkc]
    have hu' := (Finset.card_le_card hu).trans Finset.card_biUnion_le
    apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr hu')
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro e he
    have hF := (mem_filter.mp he).1
    have hmul : ((bad e ∩ G (S \ vars e)).card:ℝ) * Fintype.card (V → A) ≤
        ((bad e).card:ℝ) * (G (S \ vars e)).card := by
      exact_mod_cast independent (S:=S) (hb e hF) (local_avoid hb _)
    apply le_of_mul_le_mul_right _ hn
    apply hmul.trans
    calc
      _ ≤ (p e * Fintype.card (V → A)) * (G (S \ vars e)).card :=
        mul_le_mul_of_nonneg_right (hprob e hF) (by positivity)
      _ = _ := by ring
  have hpos := positive (fun s => ((G s).card:ℝ)) (fun _ => by positivity) h0 F vars p hp hc hstar loss univ
  have hh : 0 < (G univ).card := by exact_mod_cast hpos
  obtain ⟨f,hf⟩ := card_pos.mp hh
  exact ⟨f,fun e he => mem_avoid.mp hf e he (subset_univ _)⟩
end MultiScale187.Incidence
end

section
namespace MultiScale187.Forms

abbrev Sig := Bool × Bool
noncomputable def sign (z : ℝ) : Sig := (decide (z < 0),decide (0 < z))
noncomputable def scaleSig (a : ℝ) (s : Sig) : Sig :=
  if a=0 then (false,false) else if 0<a then s else (s.2,s.1)

theorem sign_mul (a z : ℝ) : sign (a*z) = scaleSig a (sign z) := by
  unfold sign scaleSig
  rcases lt_trichotomy a 0 with h | h | h
  · simp [h.ne,not_lt_of_ge h.le,mul_neg_iff,mul_pos_iff,h]
  · simp [h]
  · simp [h.ne',not_lt_of_ge h.le,mul_neg_iff,h]

noncomputable def rebuild (a : ℝ) (s t : Sig) : Sig :=
  if t = (false,false) then scaleSig a s else t

theorem sign_rebuild {z a w : ℝ} (h : |a*w| ≤ |z|) :
    rebuild a (sign w) (sign (z-a*w)) = sign z := by
  unfold rebuild
  by_cases he : z-a*w = 0
  · rw [he,show sign 0 = (false,false) by simp [sign],ite_eq_left rfl,← sign_mul,sub_eq_zero.mp he]
  have hne : sign (z-a*w) ≠ (false,false) := by
    rcases lt_or_gt_of_ne he with h | h <;> simp [sign,h]
  rw [ite_eq_right hne]
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz] at h
    have hpos : 0 < z-a*w := lt_of_le_of_ne (sub_nonneg.mpr ((le_abs_self _).trans h)) (Ne.symm he)
    have hpos' : 0 < z := by linarith only [hpos,(abs_le.mp h).1]
    simp [sign,hpos,hpos',not_lt_of_ge hpos.le,not_lt_of_ge hpos'.le]
  · rw [abs_of_neg hz] at h
    have hneg : z-a*w < 0 := lt_of_le_of_ne (by linarith only [(abs_le.mp h).1]) he
    simp [sign,hneg,hz,not_lt_of_ge hneg.le,not_lt_of_ge hz.le]

variable {X ι : Type*}
def Aff : List (X → ℝ) → (X → ℝ) → Prop
  | [], f => ∃ b, ∀ x, f x = b
  | g :: G, f => ∃ a, Aff G (fun x => f x - a*g x)

theorem Aff.sub_scale {G : List (X → ℝ)} {f g : X → ℝ}
    (hf : Aff G f) (hg : Aff G g) (c : ℝ) : Aff G (fun x => f x-c*g x) := by
  induction G generalizing f g with
  | nil =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    exact ⟨a-c*b,fun x => by simp [ha,hb]⟩
  | cons w G ih =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    refine ⟨a-c*b,?_⟩
    convert ih ha hb using 1
    funext x
    ring

variable [Fintype ι]

/-- At each point pivot on the closest nonconstant hyperplane. The sign of
each other form is determined by the lower-dimensional residual unless it
vanishes; for a zero residual the pivot's sign suffices. -/
theorem sign_cover (G : List (X → ℝ)) (f : ι → X → ℝ) (hf : ∀ i, Aff G (f i)) :
    ∃ S : Finset (ι → Sig), S.card ≤ (4*Fintype.card ι+1)^G.length ∧
      ∀ x, (fun i => sign (f i x)) ∈ S := by
  classical
  induction G generalizing f with
  | nil =>
    simp only [Aff] at hf
    choose b hb using hf
    exact ⟨{fun i => sign (b i)},by simp,fun x => by simp [hb]⟩
  | cons g G ih =>
    simp only [Aff] at hf
    choose a ha using hf
    let T : Finset ι := Finset.univ.filter (fun i => a i ≠ 0)
    let B := (4*Fintype.card ι+1)^G.length
    by_cases hT : T.Nonempty
    · let R (i j : ι) (x : X) := f j x - (a j/a i)*f i x
      have hR (i : ι) (hi : i ∈ T) (j : ι) : Aff G (R i j) := by
        have hi' : a i ≠ 0 := (Finset.mem_filter.mp hi).2
        convert (ha j).sub_scale (ha i) (a j/a i) using 1
        funext x
        unfold R
        field_simp
        ring
      have hcov (i : ι) : ∃ S : Finset (ι → Sig), S.card ≤ B ∧
          (i ∈ T → ∀ x, (fun j => sign (R i j x)) ∈ S) := by
        by_cases h : i ∈ T
        · obtain ⟨s,hs,hx⟩ := ih (R i) (hR i h)
          exact ⟨s,hs,fun _ => hx⟩
        · exact ⟨∅,by simp,fun hi => False.elim (h hi)⟩
      choose S hcard hmem using hcov
      let pack (i : ι) (s : Sig) (v : ι → Sig) (j : ι) := rebuild (a j/a i) s (v j)
      let out (i : ι) := Finset.univ.biUnion (fun s : Sig => (S i).image (pack i s))
      refine ⟨T.biUnion out,?_,?_⟩
      · have hout (i : ι) : (out i).card ≤ 4*B := by
          apply Finset.card_biUnion_le.trans
          calc
            _ ≤ ∑ _s : Sig, B := Finset.sum_le_sum (fun _ _ => Finset.card_image_le.trans (hcard i))
            _ = 4*B := by simp [Sig]
        apply Finset.card_biUnion_le.trans
        calc
          _ ≤ ∑ _i ∈ T, 4*B := Finset.sum_le_sum (fun i _ => hout i)
          _ = T.card * (4*B) := by simp
          _ ≤ Fintype.card ι * (4*B) := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
          _ ≤ _ := by
            rw [List.length_cons,pow_succ]
            rw [show Fintype.card ι * (4*B) = B * (4*Fintype.card ι) by ring]
            exact Nat.mul_le_mul_left B (by omega)
      · intro x
        obtain ⟨i,hi,hmin⟩ := T.exists_min_image (fun j => |f j x| / |a j|) hT
        have hi' : a i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hle (j : ι) : |a j / a i * f i x| ≤ |f j x| := by
          by_cases hj : a j = 0
          · simp [hj]
          have hh := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
          rw [div_le_div_iff₀ (abs_pos.mpr hi') (abs_pos.mpr hj)] at hh
          rw [abs_mul,abs_div,div_mul_eq_mul_div,div_le_iff₀ (abs_pos.mpr hi'),mul_comm |a j|]
          exact hh
        refine Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_biUnion.mpr
          ⟨sign (f i x),Finset.mem_univ _, Finset.mem_image.mpr ⟨_,hmem i hi x,?_⟩⟩⟩
        funext j
        exact sign_rebuild (hle j)
    · have hall (i : ι) : a i = 0 := by
        by_contra hi
        exact hT ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      have hf' (i : ι) : Aff G (f i) := by simpa [hall] using ha i
      obtain ⟨S,hs,hm⟩ := ih f hf'
      refine ⟨S,hs.trans ?_,hm⟩
      rw [List.length_cons,pow_succ]
      exact Nat.le_mul_of_pos_right _ (by omega)

end MultiScale187.Forms
end

section
namespace MultiScale187
variable {X Y Z ι : Type*}

def Covered (f : X → Y) (B : ℕ) : Prop :=
  ∃ S : Finset Y, S.card ≤ B ∧ ∀ x, f x ∈ S

theorem Covered.refine {f : X → Y} {g : X → Z} {B : ℕ}
    (h : Covered f B) (hdet : ∀ x y, f x = f y → g x = g y) : Covered g B := by
  classical
  obtain ⟨S,hc,hm⟩ := h
  by_cases hx : Nonempty X
  · let F (v : Y) : X := if h' : ∃ x, f x = v then h'.choose else Classical.choice hx
    refine ⟨S.image (fun v => g (F v)),Finset.card_image_le.trans hc,?_⟩
    intro x
    refine Finset.mem_image.mpr ⟨f x,hm x,hdet _ x ?_⟩
    have h' : ∃ t, f t = f x := ⟨x,rfl⟩
    unfold F
    rw [dif_pos h']
    exact h'.choose_spec
  · exact ⟨∅,by simp,fun x => (hx ⟨x⟩).elim⟩

theorem Covered.split {f : X → Y} {g : X → Z} {A B : ℕ}
    (h : Covered f A) (hdep : ∀ v, Covered (fun x : {x // f x = v} => g x.val) B) :
    Covered g (A*B) := by
  classical
  obtain ⟨S,hc,hm⟩ := h
  unfold Covered at hdep
  choose T ht hmem using hdep
  refine ⟨S.biUnion T,Finset.card_biUnion_le.trans ?_,?_⟩
  · calc
      _ ≤ ∑ _v ∈ S, B := Finset.sum_le_sum (fun v _ => ht v)
      _ = S.card * B := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  · intro x
    exact Finset.mem_biUnion.mpr ⟨f x,hm x,hmem _ ⟨x,rfl⟩⟩

namespace Forms

theorem Aff.const (G : List (X → ℝ)) (c : ℝ) : Aff G (fun _ => c) := by
  induction G with
  | nil => exact ⟨c,fun _ => rfl⟩
  | cons g G h => exact ⟨0,by simpa using h⟩

theorem Aff.sub_const {G : List (X → ℝ)} {f : X → ℝ}
    (hf : Aff G f) (c : ℝ) : Aff G (fun x => f x-c) := by
  simpa using hf.sub_scale (Aff.const G c) 1

theorem Aff.add {G : List (X → ℝ)} {f g : X → ℝ} (hf : Aff G f) (hg : Aff G g) :
    Aff G (fun x => f x + g x) := by
  simpa using hf.sub_scale hg (-1)

theorem Aff.mul {G : List (X → ℝ)} {f : X → ℝ} (hf : Aff G f) (c : ℝ) :
    Aff G (fun x => c * f x) := by
  simpa using (Aff.const G 0).sub_scale hf (-c)

theorem Aff.of_mem {G : List (X → ℝ)} {f : X → ℝ} (hf : f ∈ G) : Aff G f := by
  induction G with
  | nil => simp at hf
  | cons g G ih =>
    rcases List.mem_cons.mp hf with rfl | h
    · refine ⟨1,?_⟩
      simpa using Aff.const G 0
    · exact ⟨0,by simpa using ih h⟩

variable [Fintype ι]
theorem floor_cover {G : List (X → ℝ)} {lo : ℤ} {n : ℕ} (f : ι → X → ℝ)
    (ha : ∀ i, Aff G (f i))
    (hl : ∀ i x, (lo:ℝ) ≤ f i x) (hu : ∀ i x, f i x < (lo:ℝ)+n) :
    Covered (fun x i => ⌊f i x⌋) ((4*(Fintype.card ι*n)+1)^G.length) := by
  let forms (p : ι × Fin n) (x : X) := f p.1 x - ((lo:ℝ)+p.2.val)
  have hforms : ∀ p, Aff G (forms p) := fun p => (ha _).sub_const _
  have hc : Covered (fun x p => sign (forms p x)) ((4*(Fintype.card ι*n)+1)^G.length) := by
    simpa [Covered] using sign_cover G forms hforms
  apply hc.refine
  intro x y he
  funext i
  have hle (u v : X) (h : (fun p => sign (forms p u)) = (fun p => sign (forms p v))) :
      ⌊f i u⌋ ≤ ⌊f i v⌋ := by
    have h1 : lo ≤ ⌊f i u⌋ := Int.le_floor.mpr (hl i u)
    have h2 : ⌊f i u⌋ < lo+n := Int.floor_lt.mpr (by push_cast; exact hu i u)
    let l : Fin n := ⟨(⌊f i u⌋-lo).toNat,by omega⟩
    have h3 : (lo:ℝ)+l.val = (⌊f i u⌋:ℝ) := by
      have hh : lo+(l.val:ℤ) = ⌊f i u⌋ := by unfold l; simp only; omega
      exact_mod_cast hh
    have hh : forms (i,l) u < 0 ↔ forms (i,l) v < 0 :=
      decide_eq_decide.mp (congrArg Prod.fst (congrFun h (i,l)))
    simp only [forms,h3,sub_neg] at hh
    exact Int.le_floor.mpr (le_of_not_gt (mt hh.mpr (not_lt_of_ge (Int.floor_le _))))
  exact le_antisymm (hle x y he) (hle y x he.symm)

theorem mask_cover (K : ℕ) (a b : X → ℝ) :
    Covered (fun x (j : Fin K) => ⌊Int.fract (a x) + (j.val:ℝ)*Int.fract (b x)⌋)
    ((4*(K*K)+1)^2) := by
  let G : List (X → ℝ) := [fun x => Int.fract (a x), fun x => Int.fract (b x)]
  let f (j : Fin K) (x : X) := Int.fract (a x) + (j.val:ℝ)*Int.fract (b x)
  have ha (j) : Aff G (f j) :=
    (Aff.of_mem (f:=fun x => Int.fract (a x)) (by simp [G])).add
      ((Aff.of_mem (f:=fun x => Int.fract (b x)) (by simp [G])).mul j.val)
  have hl (j x) : ((0:ℤ):ℝ) ≤ f j x := by
    rw [Int.cast_zero]
    exact add_nonneg (Int.fract_nonneg _) (mul_nonneg (by positivity) (Int.fract_nonneg _))
  have hu (j x) : f j x < ((0:ℤ):ℝ)+K := by
    have hK : (j.val:ℝ) + 1 ≤ K := by exact_mod_cast j.isLt
    have h1 := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) j.val) (Int.fract_lt_one (b x)).le
    unfold f
    rw [Int.cast_zero]
    linarith only [Int.fract_lt_one (a x),hK,h1]
  simpa [G] using floor_cover f ha hl hu

end Forms
end MultiScale187
end

section
namespace MultiScale187.Forms
variable {X ι J : Type*} [Fintype ι] [Fintype J]

/-- For a fixed carry word the band on one unwrapped piece has just six
coefficients, regardless of torus dimension. -/
theorem band_cover (w m : J → ℝ) (a b c : ι → X → ℝ) (R : ℕ)
    (hu : ∀ j x, (∑ i, (a i x + w j*b i x + m j*c i x)^2) < R) :
    Covered (fun x j => ⌊∑ i, (a i x + w j*b i x + m j*c i x)^2⌋)
      ((4*(Fintype.card J*R)+1)^6) := by
  let f (j : J) (x : X) := ∑ i, (a i x + w j*b i x + m j*c i x)^2
  let A0 (x : X) := ∑ i, (a i x)^2
  let A1 (x : X) := ∑ i, 2*a i x*b i x
  let A2 (x : X) := ∑ i, 2*a i x*c i x
  let A3 (x : X) := ∑ i, (b i x)^2
  let A4 (x : X) := ∑ i, 2*b i x*c i x
  let A5 (x : X) := ∑ i, (c i x)^2
  let G := [A0,A1,A2,A3,A4,A5]
  have ha (j) : Aff G (f j) := by
    have heq : f j = fun x => A0 x + w j*A1 x + m j*A2 x +
        w j^2*A3 x + (w j*m j)*A4 x + m j^2*A5 x := by
      funext x
      unfold f A0 A1 A2 A3 A4 A5
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [heq]
    repeat' first | apply Aff.add | apply Aff.mul | apply Aff.of_mem; simp [G]
  have h0 (j x) : ((0:ℤ):ℝ) ≤ f j x := by
    rw [Int.cast_zero]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h1 (j x) : f j x < ((0:ℤ):ℝ)+R := by simpa [f] using hu j x
  simpa [G] using floor_cover f ha h0 h1

/-- The exception at one cut is described by one bit per position, fixed in
advance. This variant uses twelve coefficient slots to count both pieces at once. -/
theorem two_piece_cover (w m : J → ℝ) (jump : J → Bool)
    (a b c a' b' c' : ι → X → ℝ) (R : ℕ)
    (hu : ∀ j x, (∑ i, (if jump j then (a' i x + w j*b' i x + m j*c' i x)^2
      else (a i x + w j*b i x + m j*c i x)^2)) < R) :
    Covered (fun x j => ⌊∑ i, (if jump j then (a' i x + w j*b' i x + m j*c' i x)^2
      else (a i x + w j*b i x + m j*c i x)^2)⌋)
      ((4*(Fintype.card J*R)+1)^12) := by
  classical
  let J0 := {j : J // jump j = false}
  let J1 := {j : J // jump j = true}
  have hu0 (j : J0) (x : X) : (∑ i, (a i x+w j.val*b i x+m j.val*c i x)^2) < R := by
    simpa [j.property] using hu j.val x
  have hu1 (j : J1) (x : X) : (∑ i, (a' i x+w j.val*b' i x+m j.val*c' i x)^2) < R := by
    simpa [j.property] using hu j.val x
  have h0 := band_cover (fun j : J0 => w j.val) (fun j : J0 => m j.val) a b c R hu0
  have h1 := band_cover (fun j : J1 => w j.val) (fun j : J1 => m j.val) a' b' c' R hu1
  obtain ⟨S,hS,hm⟩ := h0
  obtain ⟨T,hT,hn⟩ := h1
  let pack (z : (J0 → ℤ) × (J1 → ℤ)) (j : J) : ℤ :=
    if h : jump j = true then z.2 ⟨j,h⟩ else z.1 ⟨j,by simpa using h⟩
  refine ⟨(S ×ˢ T).image pack, Finset.card_image_le.trans ?_,?_⟩
  · rw [Finset.card_product, show (12:ℕ) = 6+6 by decide,pow_add]
    apply Nat.mul_le_mul
    · apply hS.trans
      have hh : Fintype.card J0 ≤ Fintype.card J := Fintype.card_subtype_le _
      gcongr
    · apply hT.trans
      have hh : Fintype.card J1 ≤ Fintype.card J := Fintype.card_subtype_le _
      gcongr
  · intro x
    refine Finset.mem_image.mpr ⟨(_, _),Finset.mem_product.mpr ⟨hm x,hn x⟩,?_⟩
    funext j
    by_cases hj : jump j = true <;> simp [pack,hj]

end MultiScale187.Forms
end

section
namespace MultiScale187.Scale
open Filter

/-- We thin the scale sequence to sixteenth powers to eliminate ceilings in
all principal exponents. There is still a complete extra active layer. -/
def len (j : ℕ) := 2^(16*j)
def low (j : ℕ) := 2^(4*len j)
def block (j : ℕ) := 2^(len j)

theorem len_pos (j : ℕ) : 0 < len j := by unfold len; positivity

theorem len_succ (j : ℕ) : len (j+1) = len j * 65536 := by
  unfold len
  rw [mul_add,pow_add]
  norm_num

theorem len_strict : StrictMono len := by
  intro i j hij
  exact Nat.pow_lt_pow_right (by decide) (by omega : 16*i < 16*j)

theorem low_strict : StrictMono low := by
  intro i j hij
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left (len_strict hij) (by decide))

theorem in_scale {J d : ℕ} (hd : low J ≤ d) :
    ∃ j, J ≤ j ∧ j ≤ d ∧ low j ≤ d ∧ d < low (j+1) := by
  have hex : ∃ j, d < low j := ⟨d+1, Nat.lt_of_succ_le (low_strict.id_le _)⟩
  let k := Nat.find hex
  have hk : d < low k := Nat.find_spec hex
  have hj : J < k := low_strict.lt_iff_lt.mp (hd.trans_lt hk)
  have hm : low (k-1) ≤ d := le_of_not_gt (Nat.find_min hex (show k-1 < k by omega))
  exact ⟨k-1,by omega,(low_strict.id_le _).trans hm,hm,by rwa [show k-1+1 = k by omega]⟩

theorem length_lower {j d m : ℕ} (hd : low j ≤ d)
    (hm : (1-(1/2:ℝ))*Real.log (d:ℝ)/Real.log 2 < m) :
    2*len j ≤ m := by
  have hx : (2:ℝ)^(4*len j) ≤ (d:ℝ) := by exact_mod_cast hd
  have hl := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at hl
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm' := (div_lt_iff₀ h2).mp hm
  have hh : ((2:ℝ)*len j) < m := by
    apply lt_of_mul_lt_mul_right _ h2.le
    push_cast at hl
    linarith only [hl,hm']
  exact (by exact_mod_cast hh.le)

theorem span {j d : ℕ} (hd : d < low (j+1)) :
    2*len j*d < block (j+2) := by
  have he : 2*len j+4*len (j+1) < len (j+2) := by
    rw [show j+2=j+1+1 by omega,len_succ (j+1),len_succ j]
    have hp := len_pos j
    omega
  have h : 2*len j*d ≤ 2^(2*len j) * 2^(4*len (j+1)) :=
    Nat.mul_le_mul Nat.lt_two_pow_self.le hd.le
  rw [← pow_add] at h
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) he)

theorem interval {a d K B : ℕ} (hb : 2*K*d < B) :
    ∃ r : ℕ, r ≤ K ∧ ∀ i < K, (a+r*d+i*d)/B=(a+r*d)/B := by
  have hp : 0 < B := by omega
  have hu : a < (a/B+1)*B := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hl := Nat.div_mul_le_self a B
  by_cases h : a+K*d < (a/B+1)*B
  · refine ⟨0,by omega,?_⟩
    intro i hi
    simp only [zero_mul,add_zero]
    exact Nat.div_eq_of_lt_le (by omega) ((Nat.add_le_add_left (Nat.mul_le_mul_right d hi.le) a).trans_lt h)
  · refine ⟨K,le_refl _,?_⟩
    intro i hi
    have hmax : a+K*d+i*d < (a/B+1+1)*B := by
      have hle := Nat.mul_le_mul_right d hi.le
      rw [mul_assoc] at hb
      rw [add_mul (a/B+1) 1,one_mul]
      omega
    rw [Nat.div_eq_of_lt_le (k:=a/B+1) (n:=B) (m:=a+K*d+i*d) (by omega) hmax,
      Nat.div_eq_of_lt_le (k:=a/B+1) (n:=B) (m:=a+K*d) (by omega) (by omega)]

theorem freeze {a b j l : ℕ} (hl : j ≤ l) (he : a / block j = b / block j) :
    a / block l = b / block l := by
  have h : block l = block j * 2^(len l-len j) := by
    unfold block
    rw [← pow_add, Nat.add_sub_of_le (len_strict.monotone hl)]
  rw [h,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,he]

def Core (j a d : ℕ) : Prop :=
  low j ≤ d ∧ d < low (j+1) ∧
  ∀ i < len j, (a+i*d)/block (j+2) = a/block (j+2)

/-- A proof for bounded scale indices and one aligned window at each
progression suffices for precisely the frozen target. -/
theorem of_core (J : ℕ)
    (h : ∀ n : ℕ, ∃ c : ℕ → Bool, ∀ j, J ≤ j → j ≤ n →
      ∀ a d, Core j a d → ¬Mono c a d (len j)) :
(
letI := Classical.propDecidable;
∃ c : ℕ → Bool, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
  ∀ᶠ d : ℕ in Filter.atTop, ∀ a m : ℕ,
    (1 - δ) * Real.log (d : ℝ) / Real.log 2 < (m : ℝ) →
      ¬ ∃ b : Bool, ∀ i : ℕ, i < m → c (a + i * d) = b
) := by
  apply of_finite_windows (low J) id strictMono_id
  intro n
  obtain ⟨c,hc⟩ := h n
  refine ⟨c,?_⟩
  intro d a m hd hn _ _ hm hmono
  obtain ⟨j,hj,hjd,hlo,hhi⟩ := in_scale hd
  obtain ⟨r,hr,hwin⟩ := interval (a:=a) (span hhi)
  apply hc j hj (hjd.trans hn) _ _ ⟨hlo,hhi,hwin⟩
  obtain ⟨b,hb⟩ := hmono
  refine ⟨b,?_⟩
  intro i hi
  have hlen := length_lower hlo hm
  rw [add_assoc,← add_mul]
  exact hb _ (by omega)
end MultiScale187.Scale
end

section
namespace MultiScale187.Incidence
open Finset
variable {V A : Type*} [DecidableEq V] [Fintype V] [Fintype A]

/-- A product certificate bounds the fraction of all finite assignments.
No independence hypothesis needs to be supplied by the caller. -/
theorem moment (T : Finset V) (P : Finset (V → A)) (w : V → A → ℝ) (p : V → ℝ)
    (hw : ∀ i a, 0 ≤ w i a)
    (hp : ∀ i ∈ T, ∑ a, w i a ≤ p i * Fintype.card A)
    (hP : ∀ f ∈ P, 1 ≤ ∏ i ∈ T, w i (f i)) :
    (P.card:ℝ) ≤ (∏ i ∈ T, p i) * Fintype.card (V → A) := by
  let W (i : V) (a : A) := if i ∈ T then w i a else 1
  have hW (i : V) (a : A) : 0 ≤ W i a := by
    unfold W
    split
    · exact hw _ _
    · exact zero_le_one
  calc
    _ = ∑ _f ∈ P, (1:ℝ) := by simp
    _ ≤ ∑ f ∈ P, ∏ i, W i (f i) := by
      apply sum_le_sum
      intro f hf
      unfold W
      rw [prod_ite_mem, univ_inter]
      exact hP f hf
    _ ≤ ∑ f : V → A, ∏ i, W i (f i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => prod_nonneg (fun i _ => hW i _))
    _ = ∏ i, ∑ a, W i a := (Fintype.prod_sum (κ:=fun _ => A) W).symm
    _ ≤ ∏ i, ((if i ∈ T then p i else 1) * Fintype.card A) := by
      apply prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => hW _ _))
      intro i _
      by_cases hi : i ∈ T
      · simpa [W,hi] using hp i hi
      · simp [W,hi]
    _ = _ := by
      rw [prod_mul_distrib,prod_ite_mem,univ_inter,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]

noncomputable def light (T : Finset V) (b : Bool) : Finset (V → Bool) :=
  univ.filter (fun f => 4*(T.filter (fun i => f i = b)).card < T.card)

theorem fair_count (T : Finset V) (b : Bool) :
    ((light T b).card:ℝ) ≤ (9/10:ℝ)^T.card * Fintype.card (V → Bool) := by
  let w (_ : V) (a : Bool) : ℝ := if a=b then (4/5)^3 else 5/4
  have hm : ∀ i ∈ T, ∑ a, w i a ≤ (9/10:ℝ) * Fintype.card Bool := by
    intro i _
    cases b <;> norm_num [w,Fintype.sum_bool]
  have hcert (f : V → Bool) (hf : f ∈ light T b) : 1 ≤ ∏ i ∈ T, w i (f i) := by
    have hh : 4*(T.filter (fun i => f i = b)).card < T.card := (mem_filter.mp hf).2
    have hcard := card_filter_add_card_filter_not (s:=T) (fun i => f i = b)
    let l := (T.filter (fun i => f i = b)).card
    let r := (T.filter (fun i => ¬ f i = b)).card
    have hl : 3*l ≤ r := by unfold l r; omega
    unfold w
    rw [prod_ite,prod_const,prod_const,← pow_mul]
    change 1 ≤ (4/5:ℝ)^(3*l) * (5/4:ℝ)^r
    calc
      _ = (4/5:ℝ)^(3*l) * (5/4:ℝ)^(3*l) := by rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hl) (by positivity)
  have h := moment T (light T b) w (fun _ => 9/10)
    (fun _ _ => by unfold w; split <;> norm_num) hm hcert
  rwa [prod_const] at h

theorem union_bound [DecidableEq A] (P : Bool → Finset (V → A)) (z : ℝ)
    (h : ∀ b, ((P b).card:ℝ) ≤ z * Fintype.card (V → A)) :
    ((P false ∪ P true).card:ℝ) ≤ (2*z) * Fintype.card (V → A) := by
  have hu : ((P false ∪ P true).card:ℝ) ≤ ((P false).card:ℝ)+(P true).card :=
    by exact_mod_cast card_union_le (P false) (P true)
  linarith only [hu,h false,h true]

theorem fair_outer (F : Finset (Finset V)) (hne : ∀ T ∈ F, T.Nonempty)
    {c : ℝ} (hc : 1 ≤ c)
    (hstar : ∀ x, c * ∑ T ∈ star F id x, (2*(9/10:ℝ)^T.card)*c^T.card ≤ c-1) :
    ∃ f : V → Bool, ∀ T ∈ F, ∀ b, T.card ≤ 4*(T.filter (fun i => f i = b)).card := by
  let bad (T : Finset V) := light T false ∪ light T true
  have hloc (T) (_ : T ∈ F) : Local T (bad T) := by
    intro f g hfg hf
    have h (b) : T.filter (fun i => f i = b) = T.filter (fun i => g i = b) :=
      filter_congr (fun i hi => by rw [hfg i hi])
    simpa only [bad,light,mem_union,mem_filter,mem_univ,true_and,h] using hf
  obtain ⟨f,hf⟩ := avoid_all F id bad hne hloc (fun T => 2*(9/10)^T.card)
    (fun _ _ => by positivity) (fun T _ => union_bound (light T) _ (fair_count T)) hc hstar
  refine ⟨f,?_⟩
  intro T ht b
  have h := hf T ht
  simp only [bad,light,mem_union,mem_filter,mem_univ,true_and,not_or,not_lt] at h
  cases b <;> tauto
end MultiScale187.Incidence
end

section
namespace MultiScale187.Incidence
open Finset

variable {V A : Type*} [DecidableEq V] [Fintype V] [Fintype A] [DecidableEq A]

def shade (o : A) (b : Bool) (a : A) : Bool := if a = o then !b else b
noncomputable def prob (p : ℝ) (c b : Bool) : ℝ := if c=b then 1-p else p

theorem one_shade (o : A) (b c : Bool) {p : ℝ} (hp : p * Fintype.card A = 1) :
    (∑ a, if shade o c a = b then (1:ℝ) else 0) = prob p c b * Fintype.card A := by
  have h1 : (∑ a : A, if a=o then (1:ℝ) else 0) = 1 := by simp
  have h2 : (∑ a : A, if a=o then (0:ℝ) else 1) = (Fintype.card A:ℝ)-1 := by
    have hadd : (∑ a : A, if a=o then (0:ℝ) else 1) +
        (∑ a : A, if a=o then (1:ℝ) else 0) = (Fintype.card A:ℝ) := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _a : A, (1:ℝ) := sum_congr rfl (fun i _ => by split <;> norm_num)
        _ = _ := by simp
    linarith only [h1,hadd]
  by_cases he : c=b
  · rw [prob,ite_eq_left he,sub_mul,one_mul,hp,←h2]
    apply sum_congr rfl
    intro i _
    subst c
    by_cases h : i=o <;> cases b <;> simp [shade,h]
  · rw [prob,ite_eq_right he,hp,←h1]
    apply sum_congr rfl
    intro i _
    by_cases h : i=o <;> cases b <;> cases c <;> simp_all only [shade,h,ite_true,ite_false,
      Bool.not_false,Bool.not_true,Bool.false_eq_true,Bool.true_eq_false,not_true_eq_false,
      not_false_eq_true]

noncomputable def flat (o : A) (f : V → Bool) (T : Finset V) (b : Bool) : Finset (V → A) :=
  univ.filter (fun g => ∀ i ∈ T, shade o (f i) (g i) = b)

theorem flat_card (o : A) (f : V → Bool) (T : Finset V) (b : Bool)
    {p : ℝ} (hp : p * Fintype.card A = 1) :
    ((flat o f T b).card:ℝ) ≤ (∏ i ∈ T, prob p (f i) b) * Fintype.card (V → A) := by
  apply moment T _ (fun i a => if shade o (f i) a = b then 1 else 0)
  · intro i a
    split <;> norm_num
  · exact fun i _ => (one_shade o b (f i) hp).le
  · intro g hg
    have he : ∀ i ∈ T, shade o (f i) (g i) = b := (mem_filter.mp hg).2
    apply le_of_eq
    exact (prod_eq_one (fun i hi => ite_eq_left (he i hi))).symm

theorem flat_ordinary {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1/2)
    (f : V → Bool) (T : Finset V) (b : Bool) :
    (∏ i ∈ T, prob p (f i) b) ≤ (1-p)^T.card := by
  rw [← prod_const]
  apply prod_le_prod₀
  · intro i hi
    unfold prob
    split <;> linarith only [h0,h1]
  · intro i hi
    unfold prob
    split <;> linarith only [h0,h1]

theorem flat_balanced {p q : ℝ} (h0 : 0 < p) (h1 : p ≤ 1/2)
    (hq : 0 < q) (hq' : q ≤ 1) (hp : p = q^16)
    (f : V → Bool) (T : Finset V) (b : Bool)
    (hb : T.card ≤ 16*(T.filter (fun i => f i ≠ b)).card) :
    (∏ i ∈ T, prob p (f i) b) ≤ q^T.card := by
  unfold prob
  rw [prod_ite,prod_const,prod_const]
  calc
    _ ≤ 1 * p^(T.filter (fun i => f i ≠ b)).card :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (by linarith only [h1]) (by linarith only [h0]))
        (by positivity)
    _ ≤ _ := by
      rw [one_mul,hp,←pow_mul]
      exact pow_le_pow_of_le_one hq.le hq' hb

theorem rare_outer (o : A) (f : V → Bool) (F : Finset (Finset V))
    (hne : ∀ T ∈ F, T.Nonempty) {p : ℝ} (hp : p * Fintype.card A = 1)
    (rate : Finset V → ℝ) (hr : ∀ T ∈ F, 0 ≤ rate T)
    (hcost : ∀ T ∈ F, ∀ b, (∏ i ∈ T, prob p (f i) b) ≤ rate T)
    {c : ℝ} (hc : 1 ≤ c)
    (hstar : ∀ x, c * ∑ T ∈ star F id x, (2*rate T)*c^T.card ≤ c-1) :
    ∃ g : V → Bool, ∀ T ∈ F, ∀ b, ¬ ∀ i ∈ T, g i = b := by
  haveI : Nonempty A := ⟨o⟩
  let bad (T : Finset V) := flat o f T false ∪ flat o f T true
  have hloc (T) (_ : T ∈ F) : Local T (bad T) := by
    intro g g' hgg hg
    have h (b : Bool) (h' : g ∈ flat o f T b) : g' ∈ flat o f T b := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      intro i hi
      rw [←hgg i hi]
      exact (mem_filter.mp h').2 i hi
    exact mem_union.mpr ((mem_union.mp hg).imp (h false) (h true))
  have hbad (T) (ht : T ∈ F) :
      ((bad T).card:ℝ) ≤ (2*rate T) * Fintype.card (V → A) :=
    union_bound (flat o f T) (rate T) (fun b =>
      (flat_card o f T b hp).trans (mul_le_mul_of_nonneg_right (hcost T ht b) (by positivity)))
  obtain ⟨g,hg⟩ := avoid_all F id bad hne hloc (fun T => 2*rate T)
    (fun T ht => mul_nonneg (by norm_num) (hr T ht)) hbad hc hstar
  refine ⟨fun i => shade o (f i) (g i),?_⟩
  intro T ht b h
  have h' : g ∈ flat o f T b := mem_filter.mpr ⟨mem_univ _,h⟩
  apply hg T ht
  cases b
  · exact mem_union_left _ h'
  · exact mem_union_right _ h'

end MultiScale187.Incidence
end

section
namespace MultiScale187.Incidence
open Finset
variable {V L : Type*} [DecidableEq V] [DecidableEq L]

/-- The blocks need cover only half of the test. The same full key may occur
in two of them, never more. No disjointness of the label images is assumed. -/
def Blocks (label : V → L) (F : Finset (Finset L)) (T : Finset V) : Prop :=
  ∃ (n : ℕ) (U : Fin n → Finset V),
    (∀ i, U i ⊆ T ∧ Set.InjOn label (U i) ∧ (U i).image label ∈ F) ∧
    T.card ≤ 2*∑ i, (U i).card ∧
    ∀ v ∈ T, (univ.filter (fun i => v ∈ U i)).card ≤ 2

theorem block_count {label : V → L} {F : Finset (Finset L)} {T : Finset V}
    (h : Blocks label F T) (f : L → Bool)
    (hf : ∀ S ∈ F, ∀ b, S.card ≤ 4*(S.filter (fun i => f i = b)).card) (b : Bool) :
    T.card ≤ 16*(T.filter (fun v => f (label v) ≠ b)).card := by
  obtain ⟨n,U,hu,ht,hm⟩ := h
  let P (v : V) := f (label v) ≠ b
  have hi (i : Fin n) : (U i).card ≤ 4*((U i).filter P).card := by
    have h' := hf _ (hu i).2.2 (!b)
    rw [card_image_of_injOn (hu i).2.1,filter_image] at h'
    have heq : (fun v => f (label v) = !b) = P := by
      funext v
      unfold P
      cases b <;> cases f (label v) <;> simp
    have heqf : ((U i).filter (fun v => f (label v) = !b)) = (U i).filter P :=
      filter_congr (fun v _ => Iff.of_eq (congrFun heq v))
    rw [heqf] at h'
    exact h'.trans (Nat.mul_le_mul_left 4 card_image_le)
  have hsum : (∑ i, ((U i).filter P).card) ≤ 2*(T.filter P).card := by
    calc
      _ = ∑ i, ∑ v ∈ T.filter P, if v ∈ U i then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro i _
        have heq : (T.filter P).filter (fun v => v ∈ U i) = (U i).filter P := by
          ext v
          simp only [mem_filter]
          exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(hu i).1 h.1,h.2⟩,h.1⟩⟩
        rw [sum_boole,heq,Nat.cast_id]
      _ = ∑ v ∈ T.filter P, ∑ i, if v ∈ U i then (1:ℕ) else 0 := sum_comm
      _ ≤ ∑ _v ∈ T.filter P, 2 := by
        apply sum_le_sum
        intro v hv
        rw [sum_boole,Nat.cast_id]
        exact hm v (mem_filter.mp hv).1
      _ = _ := by simp [mul_comm]
  have htotal := Finset.sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [← Finset.mul_sum] at htotal
  change T.card ≤ 16*(T.filter P).card
  omega

noncomputable def price (rare : Finset V → Bool) (p q : ℝ) (T : Finset V) : ℝ :=
  if rare T then (1-p)^T.card else q^T.card

variable [Fintype V] [Fintype L]

theorem two_pass (label : V → L) (F : Finset (Finset L)) (G : Finset (Finset V))
    (rare : Finset V → Bool) (hF : ∀ S ∈ F, S.Nonempty) (hG : ∀ T ∈ G, T.Nonempty)
    (hb : ∀ T ∈ G, rare T = false → Blocks label F T)
    {c1 c2 p q : ℝ} (hc1 : 1 ≤ c1) (hc2 : 1 ≤ c2)
    (h1 : ∀ x, c1 * ∑ T ∈ star F id x, (2*(9/10:ℝ)^T.card)*c1^T.card ≤ c1-1)
    (h2 : ∀ x, c2 * ∑ T ∈ star G id x, (2*price rare p q T)*c2^T.card ≤ c2-1)
    (hp : 0 < p) (hp' : p ≤ 1/2)
    (hq : 0 < q) (hq' : q ≤ 1) (hq16 : p = q^16)
    {M : ℕ} (hm : p*(M+1:ℝ) = 1) :
    ∃ color : V → Bool, ∀ T ∈ G, ∀ b, ¬ ∀ i ∈ T, color i = b := by
  obtain ⟨f,hf⟩ := fair_outer F hF hc1 h1
  have hcard : p * Fintype.card (Fin (M+1)) = 1 := by simpa using hm
  apply rare_outer (0 : Fin (M+1)) (fun i => f (label i)) G hG hcard
    (price rare p q) _ _ hc2 h2
  · intro T _
    unfold price
    split
    · exact pow_nonneg (by linarith only [hp']) _
    · exact pow_nonneg hq.le _
  · intro T ht b
    unfold price
    cases hh : rare T
    · exact flat_balanced hp hp' hq hq' hq16 _ _ b (block_count (hb T ht hh) f hf b)
    · exact flat_ordinary hp hp' _ _ b
end MultiScale187.Incidence
end

section
namespace MultiScale187
open Filter Incidence Scale

/-- The remaining deterministic construction certificate. The witnesses can
use arbitrarily large finite alphabets and arbitrarily large scale cutoffs. -/
structure Scheme (J n : ℕ) where
  K : ℕ
  L : ℕ
  label : Fin K → Fin L
  key : ℕ → Fin K
  F : Finset (Finset (Fin L))
  G : Finset (Finset (Fin K))
  rare : Finset (Fin K) → Bool
  neF : ∀ S ∈ F, S.Nonempty
  neG : ∀ T ∈ G, T.Nonempty
  blocks : ∀ T ∈ G, rare T = false → Blocks label F T
  covered : ∀ j, J ≤ j → j ≤ n → ∀ a d, Core j a d →
    ((Finset.range (len j)).image (fun i => key (a+i*d))) ∈ G
  c1 : ℝ
  c2 : ℝ
  p : ℝ
  q : ℝ
  M : ℕ
  hc1 : 1 ≤ c1
  hc2 : 1 ≤ c2
  hp : 0 < p
  hp' : p ≤ 1/2
  hq : 0 < q
  hq' : q ≤ 1
  hq16 : p = q^16
  hm : p*(M+1:ℝ) = 1
  labelBudget : ∀ x, c1 * ∑ T ∈ star F id x, (2*(9/10:ℝ)^T.card)*c1^T.card ≤ c1-1
  keyBudget : ∀ x, c2 * ∑ T ∈ star G id x, (2*price rare p q T)*c2^T.card ≤ c2-1

theorem of_scheme (J : ℕ) (h : ∀ n, Nonempty (Scheme J n)) :
(
letI := Classical.propDecidable;
∃ c : ℕ → Bool, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
  ∀ᶠ d : ℕ in Filter.atTop, ∀ a m : ℕ,
    (1 - δ) * Real.log (d : ℝ) / Real.log 2 < (m : ℝ) →
      ¬ ∃ b : Bool, ∀ i : ℕ, i < m → c (a + i * d) = b
) := by
  apply Scale.of_core J
  intro n
  obtain ⟨s⟩ := h n
  obtain ⟨g,hg⟩ := two_pass s.label s.F s.G s.rare s.neF s.neG s.blocks
    s.hc1 s.hc2 s.labelBudget s.keyBudget s.hp s.hp' s.hq s.hq' s.hq16 s.hm
  refine ⟨fun i => g (s.key i),?_⟩
  intro j hj hn a d hcore hm
  obtain ⟨b,hb⟩ := hm
  apply hg _ (s.covered j hj hn a d hcore) b
  intro v hv
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
  exact hb i (Finset.mem_range.mp hi)
end MultiScale187
end
