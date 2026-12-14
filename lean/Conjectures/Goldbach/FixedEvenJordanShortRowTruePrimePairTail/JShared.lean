import Mathlib
/- From local RootSharedProof/Proof.lean. Reuse the randomized-root calculation and expose weightedMul for one more finite expectation. -/
namespace JShared

open Finset
open scoped Classical
noncomputable section

private lemma joinRoots (S : Finset ℕ) (L : ∀ l : ℕ, Finset (ZMod l))
    (hs : ∀ l ∈ S, l.Prime) :
    ∃ U : Finset (ZMod (∏ l ∈ S, l)), U.card = ∏ l ∈ S, (L l).card ∧
      ∀ r : ℕ, (r:ZMod (∏ l ∈ S, l)) ∈ U ↔ ∀ l ∈ S, (r:ZMod l) ∈ L l := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact ⟨{0},by simp,fun r => by exact ⟨fun _ _ h => (notMem_empty _ h).elim,fun _ => mem_singleton.mpr (Subsingleton.elim _ _)⟩⟩
  | @insert p S hp ih =>
    have hsp : ∀ l ∈ S, l.Prime := fun l h => hs l (mem_insert_of_mem h)
    obtain ⟨U,hu,hr⟩ := ih hsp
    have hc : p.Coprime (∏ l ∈ S, l) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes (hs p (mem_insert_self _ _)) (hsp q hq)).mpr
        (fun he => hp (he.symm ▸ hq))
    let e := ZMod.chineseRemainder hc
    rw [prod_insert hp,prod_insert hp]
    refine ⟨((L p) ×ˢ U).map e.symm.toEquiv.toEmbedding, by simp [hu],?_⟩
    intro r
    rw [mem_map]
    constructor
    · rintro ⟨x,hx,h⟩
      change e.symm x = _ at h
      have he : x = e (r:ZMod (p * ∏ l ∈ S, l)) := by rw [← h];simp
      rw [he,map_natCast,mem_product,Prod.fst_natCast,Prod.snd_natCast,hr] at hx
      simpa only [Finset.forall_mem_insert] using hx
    intro h
    refine ⟨e (r:ZMod (p * ∏ l ∈ S, l)),?_,e.symm_apply_apply _⟩
    rw [map_natCast,mem_product,Prod.fst_natCast,Prod.snd_natCast,hr]
    simpa only [Finset.forall_mem_insert] using h

private lemma oneRoot {d : ℕ} [NeZero d] (x : ZMod d) (a H : ℕ) :
    |(∑ r ∈ Ico a (a+H), if (r:ZMod d) = x then (1:ℝ) else 0) - H/(d:ℝ)| ≤ 1 := by
  let y := x - (a:ZMod d)
  have he : (∑ r ∈ Ico a (a+H), if (r:ZMod d) = x then (1:ℝ) else 0) =
      (((range H).filter (fun n => Nat.ModEq d n y.val)).card:ℝ) := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    have h : ∀ n : ℕ, Nat.ModEq d n y.val ↔ (n:ZMod d) = y := fun n => by
      rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
    simp only [h,y,eq_sub_iff_add_eq,Nat.cast_add,add_comm (a:ZMod d)]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he,← Nat.count_eq_card_filter_range,Nat.count_modEq_card H (NeZero.pos d) y.val,
    Nat.mod_eq_of_lt y.val_lt]
  have hd : (0:ℝ)<d := by exact_mod_cast NeZero.pos d
  have hm : (↑(H % d):ℝ)<d := by exact_mod_cast Nat.mod_lt H (NeZero.pos d)
  have hn : (H:ℝ) = (↑(H/d):ℝ) * d + (↑(H % d):ℝ) := by
    exact_mod_cast (show H = H/d*d + H % d by rw [Nat.mul_comm,Nat.div_add_mod])
  have hb : (H:ℝ)/d = (↑(H/d):ℝ) + (↑(H % d):ℝ)/d := by
    rw [hn];field_simp
  have hp : 0 ≤ (↑(H % d):ℝ)/d := by positivity
  have hl := (div_le_one hd).mpr hm.le
  rw [hb,abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

private lemma manyRoots (S : Finset ℕ) (L : ∀ l : ℕ, Finset (ZMod l))
    (hs : ∀ l ∈ S, l.Prime) (hl : ∀ l ∈ S, (L l).card ≤ 3) (a H : ℕ) :
    |(∑ r ∈ Ico a (a+H), if ∀ l ∈ S, (r:ZMod l) ∈ L l then (1:ℝ) else 0) -
      H*(∏ l ∈ S, ((L l).card:ℝ)/l)| ≤ (3:ℝ)^S.card := by
  obtain ⟨U,hu,hr⟩ := joinRoots S L hs
  let d := ∏ l ∈ S,l
  let : NeZero d := ⟨(prod_pos (fun l h => (hs l h).pos)).ne'⟩
  have he (r : ℕ) : (if ∀ l ∈ S, (r:ZMod l) ∈ L l then (1:ℝ) else 0) =
      ∑ x ∈ U, if (r:ZMod d) = x then (1:ℝ) else 0 := by
    rw [sum_ite_eq]
    simp only [← hr,d]
  have hm : (H:ℝ)*(∏ l ∈ S, ((L l).card:ℝ)/l) = ∑ _ ∈ U, H/(d:ℝ) := by
    rw [prod_div_distrib,sum_const,nsmul_eq_mul,hu]
    unfold d
    push_cast
    ring
  simp_rw [he]
  rw [hm,sum_comm,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun x _ => oneRoot x a H)).trans
  rw [sum_const,nsmul_eq_mul,mul_one,hu]
  have hh := Finset.prod_le_prod hl
  rw [prod_const] at hh
  exact_mod_cast hh

private def residues {k : ℕ} (p : Fin k → ℕ) (N l : ℕ) (b : Prop) : Finset (ZMod l) :=
  let S := univ.image (fun i => (p i:ZMod l)⁻¹ * (N:ZMod l))
  if b then insert 0 S else S

private lemma memResidues {k : ℕ} (p : Fin k → ℕ) (N l : ℕ) (b : Prop)
    (hl : l.Prime) (hs : ∀ i, ¬ l ∣ p i) (r : ℕ) :
    (r:ZMod l) ∈ residues p N l b ↔
    (∃ i : Fin k, Nat.ModEq l (p i * r) N) ∨ (b ∧ l ∣ r) := by
  have hi (i : Fin k) : (p i:ZMod l)⁻¹ * (N:ZMod l) = (r:ZMod l) ↔ Nat.ModEq l (p i*r) N := by
    have hu := ZMod.coe_mul_inv_eq_one (p i) (hl.coprime_iff_not_dvd.mpr (hs i)).symm
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
    constructor
    · intro h
      rw [← h,← mul_assoc,hu,one_mul]
    · intro h
      rw [← h,← mul_assoc,mul_comm _ (p i:ZMod l),hu,one_mul]
  by_cases hb : b <;> simp [residues,hb,hi,ZMod.natCast_eq_zero_iff,or_comm]

private lemma cardResidues {k : ℕ} (p : Fin k → ℕ) (N l : ℕ) (t : ℝ)
    (hk : 1 ≤ k) (hk' : k ≤ 2) (hl : l.Prime) (hs : ∀ i, ¬ l ∣ p i) :
    (∀ b, (residues p N l b).card ≤ 3) ∧
    t * ((residues p N l True).card:ℝ) + (1-t) * ((residues p N l False).card:ℝ) =
      (if l ∣ N then 1 else if ∃ i j : Fin k, i ≠ j ∧ Nat.ModEq l (p i) (p j)
        then 1+t else (k:ℝ)+t) := by
  let : Fact l.Prime := ⟨hl⟩
  let g := fun i : Fin k => (p i:ZMod l)⁻¹ * (N:ZMod l)
  let S := univ.image g
  have he : ∀ b : Prop, residues p N l b = if b then insert 0 S else S := fun _ => rfl
  have hu : S.card ≤ k := by simpa using (card_image_le (s:=univ) (f:=g))
  have hne : 0 < S.card := card_pos.mpr ⟨g ⟨0,hk⟩,mem_image_of_mem g (mem_univ _)⟩
  constructor
  · intro b
    rw [he]
    have := card_insert_le (0:ZMod l) S
    split <;> omega
  rw [he,he,ite_true,ite_false]
  by_cases hn : l ∣ N
  · have hzero : S = {0} := by
      ext x
      simp only [S,mem_image,mem_univ,true_and,g,(ZMod.natCast_eq_zero_iff N l).mpr hn,mul_zero,
        mem_singleton]
      exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨⟨0,hk⟩,h.symm⟩⟩
    rw [hzero,ite_eq_left hn]
    simp
  have hn' : (N:ZMod l) ≠ 0 := (ZMod.natCast_eq_zero_iff N l).not.mpr hn
  have h0 : (0:ZMod l) ∉ S := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact mul_ne_zero (inv_ne_zero ((ZMod.natCast_eq_zero_iff (p i) l).not.mpr (hs i))) hn' hi
  have hi : ∀ i j, g i = g j ↔ Nat.ModEq l (p i) (p j) := by
    intro i j
    unfold g
    rw [mul_left_inj' hn',inv_inj,ZMod.natCast_eq_natCast_iff]
  rw [card_insert_of_notMem h0,ite_eq_right hn]
  split_ifs with hc
  · obtain ⟨i,j,hij,heq⟩ := hc
    have hh : S.card ≠ k := by
      intro h
      have hi' : Set.InjOn g (↑(univ : Finset (Fin k)) : Set (Fin k)) :=
        card_image_iff.mp (by simpa using h)
      exact hij (hi' (mem_univ _) (mem_univ _) ((hi i j).mpr heq))
    rw [show S.card = 1 by omega]
    push_cast
    ring
  · have hi' : Function.Injective g := fun i j heq =>
      by_contra fun hne => hc ⟨i,j,hne,(hi i j).mp heq⟩
    have hh : S.card = k := by simp [S,card_image_of_injective _ hi']
    rw [hh]
    push_cast
    ring

lemma weightedMul (P S : Finset ℕ) (t : ℕ → ℝ) (f : ℕ → Prop → ℝ) (hs : S ⊆ P) :
    (∑ A ∈ P.powerset, ((∏ l ∈ A, t l) * (∏ l ∈ P \ A, (1-t l))) *
      ∏ l ∈ S, f l (l ∈ A)) =
    ∏ l ∈ S, (t l * f l True + (1-t l)* f l False) := by
  let g := fun l b => if l ∈ S then f l b else 1
  have hg (u : ℕ → Prop) : (∏ l ∈ S, f l (u l)) = ∏ l ∈ P, g l (u l) := by
    unfold g
    rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
  have ht : (∏ l ∈ S, (t l*f l True + (1-t l)*f l False)) =
      ∏ l ∈ P, (t l*g l True + (1-t l)*g l False) := by
    have h : ∀ l, t l*g l True + (1-t l)*g l False =
        if l ∈ S then t l*f l True + (1-t l)*f l False else 1 := by
      intro l
      by_cases hl : l ∈ S <;> simp [hl,g]
    simp_rw [h]
    rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
  rw [ht,Finset.prod_add]
  apply sum_congr rfl
  intro A hA
  have ha := mem_powerset.mp hA
  have h₁ : (∏ l ∈ A, g l (l ∈ A)) = ∏ l ∈ A, g l True :=
    prod_congr rfl fun l hl => by simp [hl]
  have h₂ : (∏ l ∈ P \ A, g l (l ∈ A)) = ∏ l ∈ P \ A, g l False :=
    prod_congr rfl fun l hl => by simp [(mem_sdiff.mp hl).2]
  rw [hg (fun l => l ∈ A),← prod_sdiff ha,h₁,h₂,prod_mul_distrib,prod_mul_distrib]
  ring

private lemma averageError (P : Finset ℕ) (t : ℕ → ℝ)
    (ht : ∀ l ∈ P, 0 ≤ t l ∧ t l ≤ 1) (S : Finset ℕ) (hs : S ⊆ P)
    (f : ℕ → Prop → ℝ) (h : ℕ → ℝ)
    (hh : ∀ l ∈ S, t l*f l True + (1-t l)*f l False = h l)
    (X : Finset ℕ → ℝ) (H B : ℝ)
    (hX : ∀ A, |X A - H*(∏ l ∈ S, f l (l ∈ A))| ≤ B) :
    |(∑ A ∈ P.powerset, ((∏ l ∈ A, t l) * (∏ l ∈ P \ A, (1-t l))) * X A) -
      H*(∏ l ∈ S, h l)| ≤ B := by
  let w := fun A : Finset ℕ => (∏ l ∈ A, t l) * (∏ l ∈ P \ A, (1-t l))
  have hw : (∑ A ∈ P.powerset, w A) = 1 := by
    simpa [w] using weightedMul P ∅ t f (empty_subset P)
  have hm : (∏ l ∈ S, h l) = ∑ A ∈ P.powerset, w A * (∏ l ∈ S, f l (l ∈ A)) :=
    (prod_congr rfl hh).symm.trans (weightedMul P S t f hs).symm
  rw [hm,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ A ∈ P.powerset, w A * B := by
      apply sum_le_sum
      intro A hA
      have hn : 0 ≤ w A :=
        mul_nonneg (prod_nonneg (fun l hl => (ht l (mem_powerset.mp hA hl)).1))
          (prod_nonneg (fun l hl => sub_nonneg.mpr (ht l (mem_sdiff.mp hl).1).2))
      change |w A * X A - H * (w A * _)| ≤ _
      rw [mul_left_comm H,← mul_sub,abs_mul,abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (hX A) hn
    _ = B := by rw [← sum_mul,hw,one_mul]

private lemma squareRow (D : Finset (Finset ℕ)) (c : Finset ℕ → ℝ) (u : ℕ → Prop) :
    (∑ B ∈ D.filter (fun B => ∀ l ∈ B, u l), c B)^2 =
      ∑ B ∈ D, ∑ C ∈ D, c B * c C * (if ∀ l ∈ B ∪ C, u l then (1:ℝ) else 0) := by
  rw [sum_filter,sq,sum_mul]
  apply sum_congr rfl
  intro B _
  rw [mul_sum]
  apply sum_congr rfl
  intro C _
  have he : (∀ l ∈ B ∪ C, u l) ↔ (∀ l ∈ B, u l) ∧ (∀ l ∈ C, u l) := by
    simp only [mem_union]
    aesop
  simp only [he]
  split_ifs <;> first | tauto | ring

private lemma expandPairs (D : Finset (Finset ℕ)) (c : Finset ℕ → ℝ)
    (Ω : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (S : Finset ℕ)
    (hit : Finset ℕ → ℕ → ℕ → Prop) :
    (∑ A ∈ Ω, w A * ∑ r ∈ S,
      (∑ B ∈ D.filter (fun B => ∀ l ∈ B, hit A r l), c B)^2) =
    ∑ B ∈ D, ∑ C ∈ D, c B * c C *
      (∑ A ∈ Ω, w A * ∑ r ∈ S, if ∀ l ∈ B ∪ C, hit A r l then (1:ℝ) else 0) := by
  simp_rw [squareRow]
  have allrows (A : Finset ℕ) :
      (∑ r ∈ S, ∑ B ∈ D, ∑ C ∈ D, c B * c C *
        (if ∀ l ∈ B ∪ C, hit A r l then (1:ℝ) else 0)) =
      ∑ B ∈ D, ∑ C ∈ D, c B * c C *
        (∑ r ∈ S, if ∀ l ∈ B ∪ C, hit A r l then (1:ℝ) else 0) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro B _
    rw [sum_comm]
    simp only [mul_sum]
  simp_rw [allrows]
  simp only [mul_sum]
  rw [sum_comm (s:=Ω)]
  apply sum_congr rfl
  intro B _
  rw [sum_comm (s:=Ω)]
  apply sum_congr rfl
  intro C _
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro r _
  ring

private lemma finalPairs (P : Finset ℕ) (D : Finset (Finset ℕ)) (c : Finset ℕ → ℝ)
    (prob : Finset ℕ → ℝ) (hit : Finset ℕ → ℕ → ℕ → Prop) (h : ℕ → ℝ)
    (a H : ℕ) (hD : D ⊆ P.powerset)
    (per : ∀ S ⊆ P, |(∑ A ∈ P.powerset, prob A *
        ∑ r ∈ Ico a (a+H), if ∀ l ∈ S, hit A r l then (1:ℝ) else 0) -
        H*(∏ l ∈ S, h l)| ≤ (3:ℝ)^S.card)
    (Y : Finset ℕ → ℕ → ℝ) (hy : ∀ A r,
      Y A r = ∑ B ∈ D.filter (fun B => ∀ l ∈ B, hit A r l), c B) :
    |(∑ A ∈ P.powerset, prob A * ∑ r ∈ Ico a (a+H), (Y A r)^2) -
       (H:ℝ) * (∑ B ∈ D, ∑ C ∈ D, c B * c C * ∏ l ∈ B ∪ C, h l)| ≤
        ∑ B ∈ D, ∑ C ∈ D, |c B * c C| * (3:ℝ)^(B ∪ C).card := by
  simp_rw [hy]
  rw [expandPairs D c P.powerset prob (Ico a (a+H)) hit]
  rw [mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro B hB
  rw [mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro C hC
  rw [mul_left_comm (H:ℝ),← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (per _ (union_subset (mem_powerset.mp (hD hB)) (mem_powerset.mp (hD hC)))) (abs_nonneg _)

end

theorem shared : (by
  classical
  exact ∀ (k N : ℕ) (P : Finset ℕ) (p : Fin k → ℕ) (t : ℕ → ℝ)
    (D : Finset (Finset ℕ)) (c : Finset ℕ → ℝ),
    1 ≤ k → k ≤ 2 → D ⊆ P.powerset →
    (∀ l ∈ P, l.Prime ∧ 5 ≤ l ∧ 0 ≤ t l ∧ t l ≤ 1 ∧
      ∀ i, ¬ l ∣ p i) →
    let prob := fun A : Finset ℕ =>
      (∏ l ∈ A, t l) * (∏ l ∈ P \ A, (1 - t l))
    let hit := fun (A : Finset ℕ) (r l : ℕ) =>
      (∃ i : Fin k, Nat.ModEq l (p i * r) N) ∨ (l ∈ A ∧ l ∣ r)
    let h := fun l : ℕ => (if l ∣ N then 1
      else if ∃ i j : Fin k, i ≠ j ∧ Nat.ModEq l (p i) (p j)
      then 1 + t l else (k : ℝ) + t l) / (l : ℝ)
    let M := ∑ B ∈ D, ∑ C ∈ D, c B * c C * ∏ l ∈ B ∪ C, h l
    ∀ a H : ℕ,
      |(∑ A ∈ P.powerset, prob A * ∑ r ∈ Finset.Ico a (a+H),
        (∑ B ∈ D.filter (fun B => ∀ l ∈ B, hit A r l), c B)^2) - (H : ℝ) * M|
        ≤ ∑ B ∈ D, ∑ C ∈ D, |c B * c C| * (3 : ℝ)^(B ∪ C).card) := by
  classical
  intro k N P p t D c hk hk' hD hp prob hit h M a H
  let f := fun (l : ℕ) (b : Prop) => ((residues p N l b).card:ℝ) / l
  have hl (l : ℕ) (hP : l ∈ P) := cardResidues p N l (t l) hk hk' (hp l hP).1 (hp l hP).2.2.2.2
  have ht : ∀ l ∈ P, 0 ≤ t l ∧ t l ≤ 1 :=
    fun l hP => ⟨(hp l hP).2.2.1,(hp l hP).2.2.2.1⟩
  have hh (l : ℕ) (hP : l ∈ P) : t l * f l True + (1-t l)*f l False = h l := by
    unfold f h
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,(hl l hP).2]
  have per (S : Finset ℕ) (hs : S ⊆ P) :
      |(∑ A ∈ P.powerset, prob A *
        ∑ r ∈ Ico a (a+H), if ∀ l ∈ S, hit A r l then (1:ℝ) else 0) -
        H*(∏ l ∈ S, h l)| ≤ (3:ℝ)^S.card := by
    apply averageError P t ht S hs f h (fun l hL => hh l (hs hL))
    intro A
    let L := fun l : ℕ => residues p N l (l ∈ A)
    have he : ∀ r : ℕ, (∀ l ∈ S, hit A r l) ↔ (∀ l ∈ S, (r:ZMod l) ∈ L l) := by
      intro r
      apply forall_congr'
      intro l
      apply forall_congr'
      intro hL
      exact (memResidues p N l (l ∈ A) (hp l (hs hL)).1 (hp l (hs hL)).2.2.2.2 r).symm
    simp only [he]
    exact manyRoots S L (fun l hL => (hp l (hs hL)).1) (fun l hL => (hl l (hs hL)).1 _) a H
  exact finalPairs P D c prob hit h a H hD (by
    intro S hs
    convert per S hs using 1
    congr 1
    exact congrArg (fun v : ℝ => v - _) (sum_congr rfl (fun A _ =>
      congrArg (fun v : ℝ => prob A * v) (sum_congr rfl (fun r _ => by
        split <;> simp_all only))))) _ (by
    intro A r
    apply sum_congr _ (fun _ _ => rfl)
    ext B
    simp only [mem_filter])

end JShared
