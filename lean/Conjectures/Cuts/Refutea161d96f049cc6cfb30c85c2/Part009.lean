import Conjectures.Cuts.Refutea161d96f049cc6cfb30c85c2.Part008

section
open Finset (card_univ mem_filter mem_sdiff mem_union mem_union_left mem_union_right mem_univ
  range sum_filter sum_le_sum)
section
section

namespace GS.Fp

open scoped BigOperators Pointwise Classical

open DP SM

section FN

variable {α : Type*}

theorem eI (F : Finset α) (f : α -> α)
    (hme : ∀ a ∈ F, f a ∈ F)
    (hinv : ∀ a ∈ F, f (f a) = a)
    (Hr : ∀ a ∈ F, f a ≠ a) : Even F.card := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  simpa using Finset.sum_involution (s := F) (f := fun _ => (1 : ZMod 2))
    (fun a _ => f a) (fun _ _ => by decide) (fun a ha _ => Hr a ha) hme hinv

end FN

universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem aD {G : Type*} [AddCommGroup G] (x t q : G) : t + q - x = q - (x - t) := by
  abel

theorem mx
    (d : SD G) {x t q : G}
    (hx : x ∉ eT d)
    (ht : t ∈ Fs d x) (hq : q ∈ d.2.2.2)
    (hD : t + q - x ∈ d.1) :
    q ∈ Fs d x := by
  apply (mf d x q).mpr
  refine ⟨hq, ?_⟩
  by_contra hnot
  apply hx
  apply mem_filter.mpr
  refine ⟨mem_univ _, t, ht, q, hq, ?_, hnot⟩
  rwa [← aD]

theorem efm
    (d : SD G)
    (hF : ss d ⊆ sF d) {x t : G}
    (hx : x ∉ eT d)
    (ht : t ∈ Fs d x) :
    ∃ q ∈ Fs d x, t + q - x ∈ d.1 := by
  have Hx := hF ((mf d x t).mp ht).2
  obtain ⟨q, hq, e, he, heq⟩ := Finset.mem_sub.mp Hx
  have HN : q - (x - t) ∈ d.1 := by
    have Hn : q - (x - t) = e := by rw [← heq]; abel
    rwa [Hn]
  have hal : t + q - x ∈ d.1 := by
    rwa [aD]
  exact ⟨q, mx d hx ht hq hal, hal⟩

theorem Nl
    (d : SD G) {x t : G}
    (hx : x ∉ bT d)
    (ht : t ∈ Fs d x) : t + t - x ∉ d.1 := by
  intro hLO
  apply hx
  exact mem_union_left _
    (mem_filter.mpr ⟨mem_univ _, t, ht, hLO⟩)

theorem fq
    (d : SD G) {x t q r : G}
    (hx : x ∉ bT d)
    (ht : t ∈ Fs d x)
    (hq : q ∈ Fs d x)
    (hr : r ∈ Fs d x)
    (Ht : t + q - x ∈ d.1) (HT : t + r - x ∈ d.1) : q = r := by
  by_contra Hq
  have HQ : t ≠ q := by
    intro h
    apply Nl d hx ht
    simpa only [← h] using Ht
  have Hr : t ≠ r := by
    intro h
    apply Nl d hx ht
    simpa only [← h] using HT
  apply hx
  exact mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _, t, ht, q, hq, r, hr, HQ, Hr, Hq, Ht, HT⟩)

theorem eUf
    (d : SD G)
    (hF : ss d ⊆ sF d) {x t : G}
    (hx : x ∉ bT d ∪ eT d)
    (ht : t ∈ Fs d x) :
    ∃! q, q ∈ Fs d x /\ t + q - x ∈ d.1 := by
  have HB : x ∉ bT d :=
    fun h => hx (mem_union_left _ h)
  have hext : x ∉ eT d :=
    fun h => hx (mem_union_right _ h)
  obtain ⟨q, hq, hD⟩ := efm d hF hext ht
  refine ⟨q, ⟨hq, hD⟩, ?_⟩
  intro r hr
  exact fq d HB ht hr.1 hq hr.2 hD

theorem fsp
    (d : SD G)
    (hF : ss d ⊆ sF d) (x : G)
    (hx : x ∉ bT d ∪ eT d) :
    ∃ mAT : Fs d x -> Fs d x,
      Function.Involutive mAT /\ ∀ t, mAT t ≠ t := by
  classical
  have hex (t : Fs d x) :
      ∃! q : Fs d x, (t : G) + (q : G) - x ∈ d.1 := by
    obtain ⟨q, hq, hu⟩ := eUf d hF hx t.property
    refine ⟨⟨q, hq.1⟩, hq.2, ?_⟩
    intro r hr
    apply Subtype.ext
    exact hu r.val ⟨r.property, hr⟩
  let mAT : Fs d x -> Fs d x :=
    fun t => Classical.choose (hex t).exists
  have Ht (t : Fs d x) :
      (t : G) + (mAT t : G) - x ∈ d.1 := Classical.choose_spec (hex t).exists
  refine ⟨mAT, ?_, ?_⟩
  · intro t
    exact (hex (mAT t)).unique (Ht (mAT t)) (by simpa only [add_comm] using Ht t)
  · intro t Hx
    have h := Ht t
    rw [Hx] at h
    exact Nl d (fun HB => hx (mem_union_left _ HB)) t.property h

theorem ef
    (d : SD G)
    (hF : ss d ⊆ sF d) (x : G)
    (hx : x ∉ bT d ∪ eT d) :
    Even (sC d x) := by
  obtain ⟨mAT, hinv, Hr⟩ := fsp d hF x hx
  have Hv := eI
    (Finset.univ : Finset (Fs d x)) mAT
    (fun _ _ => mem_univ _) (fun t _ => hinv t) (fun t _ => Hr t)
  rw [← cf d x]
  simpa only [card_univ, Fintype.card_coe] using Hv

theorem fsf {G : Type*} [AddCommGroup G] [DecidableEq G] (A E0 S D : Finset G) :
    ss (D, E0, pI A E0 S D, S) ⊆
      sF (D, E0, pI A E0 S D, S) := by
  change ss (D, E0, pI A E0 S D, S) ⊆ S - D
  rw [Si]
  exact Finset.inter_subset_right

theorem Ei (A E0 S D : Finset G) (x : G)
    (hx : x ∉
      bT (D, E0, pI A E0 S D, S) ∪
      eT (D, E0, pI A E0 S D, S)) :
    Even (sC (D, E0, pI A E0 S D, S) x) :=
  ef _ (fsf A E0 S D) x hx

theorem Bt
    (d : SD G) {A T : Finset G}
    (hFA : ss d ⊆ A) (Ht : d.2.2.2 ⊆ T) :
    bT d ⊆
      RG.lT A T d.1 ∪ RG.wT A T d.1 := by
  intro x hx
  rcases mem_union.mp hx with hLO | Hw
  · obtain ⟨t, ht, hD⟩ := (mem_filter.mp hLO).2
    obtain ⟨HT, Hx⟩ := (mf d x t).mp ht
    exact mem_union_left _
      (mem_filter.mpr ⟨mem_univ _, t, Ht HT, hFA Hx, hD⟩)
  · obtain ⟨t, ht, q, hq, r, hr, hTQ, Htr, HQ, Dq, Hr⟩ :=
      (mem_filter.mp Hw).2
    obtain ⟨HT, Hx⟩ := (mf d x t).mp ht
    obtain ⟨Hq, HX⟩ := (mf d x q).mp hq
    obtain ⟨HR, hxr⟩ := (mf d x r).mp hr
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨mem_univ _, t, Ht HT, hFA Hx, q, Ht Hq, hFA HX,
      r, Ht HR, hFA hxr, HQ, ?_, ?_⟩
    · simpa only [RG.IA, add_comm] using Dq
    · simpa only [RG.IA, add_comm] using Hr

theorem cG
    (d : SD G) {A T : Finset G} {K J : ℕ}
    (hFA : ss d ⊆ A) (Ht : d.2.2.2 ⊆ T)
    (hK : ∀ t ∈ T, rC A d.1 t <= K)
    (hJ : CM.NB A J) :
    (bT d).card <= (T.card * K) * (1 + d.1.card * J) := by
  apply (Finset.card_le_card (Bt d hFA Ht)).trans
  apply RG.Ba hK
  intro ee1 hh1 ee2 hh2 Hn
  exact CM.Fc hJ T Hn

theorem cbT
    (A E0 S T D : Finset G) {K J : ℕ} (Ht : S ⊆ T)
    (hK : ∀ t ∈ T, rC (A \ E0) D t <= K)
    (hJ : CM.NB A J) :
    (bT (D, E0, pI A E0 S D, S)).card <=
      (T.card * K) * (1 + D.card * J) := by
  apply cG _ (A := A \ E0) (T := T) ?_ Ht hK
    (CM.ni Finset.sdiff_subset hJ)
  rw [Si]
  exact Finset.inter_subset_left

theorem sFC {G : Type*} [AddCommGroup G] [DecidableEq G]
    (d : SD G) (x : G) :
    sC d x ≠ 0 ↔ x ∈ ss d + d.2.2.2 := by
  exact (not_congr rZ).trans not_not

theorem fQ
    (d : SD G) :
    Finset.univ.filter (fun x => sC d x ≠ 0) =
      ss d + d.2.2.2 := by
  ext x
  simp only [mem_filter, mem_univ, true_and,
    sFC]

theorem cft
    (d : SD G) :
    (Finset.univ.filter (fun x => sC d x ≠ 0)).card <=
      (ss d).card * d.2.2.2.card := by
  rw [fQ]
  exact Finset.card_add_le

end GS.Fp

end

section

noncomputable section

namespace GS

namespace Cm

open scoped BigOperators

open DP SM PS HC

universe u

section Ds

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

def eF (d : SD G)
    (L : ℕ) (θ : ℝ) (x : G) : ℝ :=
  if sC d x <= L then (θ⁻¹) ^ (sC d x) else 0

def eO (d : SD G)
    (Y : Finset G) (L : ℕ) (θ : ℝ) : ℝ :=
  ∑ x ∈ eT d \ Y, eF d L θ x

theorem eG {G : Type*} [AddCommGroup G] [DecidableEq G] (d : SD G)
    (L : ℕ) {θ : ℝ} (Ht : 0 <= θ) (x : G) : 0 <= eF d L θ x := by
  unfold eF
  split_ifs <;> positivity

def zT (d : SD G) (Y : Finset G) :
    Finset G := by
  classical
  exact Finset.univ.filter (fun x => x ∉ Y ∪ bT d /\ sC d x = 0)

def fT (d : SD G) : Finset G := by
  classical
  exact Finset.univ.filter (fun x => sC d x ≠ 0)

def rV (a : ℕ -> ℝ) (L : ℕ) (θ bound : ℝ)
    (d : SD G) (Y : Finset G) (x : G)
    (B : Finset G) : ℝ := by
  classical
  let c := sC d x
  exact if x ∈ Y ∪ bT d then -bound else
    if c <= L then ∑ j ∈ range (L - c + 1),
      (if x ∈ eT d then min (PS.Sc a θ c j) 0
        else PS.Sc a θ c j) *
          ((rI d x ∩ B).card.choose j : ℝ)
    else 0

def aR (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ)
    (d : SD G) (x : G) (B : Finset G) : ℝ :=
  if sC d x <= L then
    ∑ j ∈ range (L - sC d x + 1),
      |PS.Sc a θ (sC d x) j| *
        ((rI d x ∩ B).card.choose j : ℝ)
  else 0

theorem mV (a : ℕ -> ℝ) (L : ℕ) (θ bound : ℝ)
    (d : SD G) (Y B : Finset G) :
    mP a L θ bound d Y B = ∑ x : G, rV a L θ bound d Y x B := by
  classical
  rw [MK]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ Y ∪ bT d
  · simp [rV, cA, sw, hx]
  · simpa only [rV, cA, sw, hx, if_false, Prod.fst, Prod.snd] using
      (Ad (rI d x ∩ B) (sC d x) L
        (fun j => if x ∈ eT d then
          min (PS.Sc a θ (sC d x) j) 0
          else PS.Sc a θ (sC d x) j))

theorem vA (a : ℕ -> ℝ) (k L : ℕ) (θ bound : ℝ)
    (d : SD G) (Y : Finset G) (x : G)
    (Hr : (sP k d).Nonempty) (hx : x ∈ Y ∪ bT d) :
    uM (sP k d) (rV a L θ bound d Y x) = -bound := by
  have hf : rV a L θ bound d Y x = fun _ => -bound := by
    funext B
    simp [rV, hx]
  rw [hf, uC _ Hr]

theorem rY (a : ℕ -> ℝ) (k L : ℕ) (θ bound : ℝ)
    (d : SD G) (Y : Finset G) (x : G)
    (hn : k - d.2.2.1.card <= (sU d).card)
    (hx : x ∉ Y ∪ bT d) (hext : x ∉ eT d) :
    uM (sP k d) (rV a L θ bound d Y x) =
      pM a L θ (sC d x)
        (sU d).card (k - d.2.2.1.card) (rI d x).card := by
  unfold rV
  simpa only [sP,hx, hext, if_false, PS.sI] using
    uI (sU d) (rI d x) _ L
      (sC d x) a θ (Rf d x) hn

theorem Ar (a : ℕ -> ℝ) (k L : ℕ) (θ : ℝ)
    (d : SD G) (x : G)
    (hn : k - d.2.2.1.card <= (sU d).card) :
    uM (sP k d) (aR a L θ d x) =
      Am a L θ (sC d x)
        (sU d).card (k - d.2.2.1.card) (rI d x).card := by
  unfold aR
  by_cases hc : sC d x <= L
  · simpa only [sP, Am, hc, if_true,
      Finset.inter_comm] using
      (UP (sU d) (rI d x)
        (k - d.2.2.1.card) (L - sC d x + 1)
        (fun j => |PS.Sc a θ (sC d x) j|)
        (Rf d x) hn)
  · simp [Am, hc, uz]

theorem NA (a : ℕ -> ℝ) (L : ℕ) (θ bound : ℝ)
    (d : SD G) (Y : Finset G) (x : G)
    (hx : x ∉ Y ∪ bT d) (B : Finset G) :
    -aR a L θ d x B <= rV a L θ bound d Y x B := by
  classical
  unfold aR rV
  simp only [hx, if_false]
  by_cases hc : sC d x <= L
  · simp only [hc, if_true]
    rw [← Finset.sum_neg_distrib]
    apply sum_le_sum
    intro j _
    rw [← neg_mul]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    split_ifs
    · exact le_min (neg_abs_le _) (neg_nonpos.mpr (abs_nonneg _))
    · exact neg_abs_le _
  · simp [hc]

theorem va (a : ℕ -> ℝ) (k L : ℕ) {θ K : ℝ}
    (bound : ℝ) (d : SD G)
    (Y : Finset G) (x : G) (ha : ∀ j : ℕ, |a j| <= 1)
    (hn : k - d.2.2.1.card <= (sU d).card)
    (Ht : 0 < θ) (hT1 : θ <= 1) (hK : 1 <= K)
    (Hk : Sp (sU d).card (k - d.2.2.1.card)
      (rI d x).card θ <= K) (hx : x ∉ Y ∪ bT d) :
    -aC L K * eF d L θ x <=
      uM (sP k d) (rV a L θ bound d Y x) := by
  have h := Uf (sP k d) _ _
    (fun B _ => NA a L θ bound d Y x hx B)
  rw [show uM (sP k d) (fun B => -aR a L θ d x B) =
      -uM (sP k d) (aR a L θ d x) by
        simp only [uM, Finset.sum_neg_distrib, neg_div], Ar a k L θ d x hn] at h
  rw [neg_mul]
  exact (neg_le_neg (Ap a L (sC d x) _ _ _ ha hn Ht hT1 hK Hk)).trans h

theorem ssi {G : Type*} [DecidableEq G] [Fintype G] (S : Finset G) (b : ℝ) :
    (∑ x : G, if x ∈ S then b else 0) = b * (S.card : ℝ) := by
  classical
  have hf : (Finset.univ : Finset G).filter (fun x => x ∈ S) = S := by
    ext x
    simp
  rw [← sum_filter, hf]
  simp [nsmul_eq_mul, mul_comm]

theorem sei
    (d : SD G) (Y : Finset G)
    (L : ℕ) (θ : ℝ) :
    (∑ x : G, if x ∈ eT d \ Y then eF d L θ x else 0) =
      eO d Y L θ := by
  classical
  have hf : (Finset.univ : Finset G).filter
      (fun x => x ∈ eT d \ Y) = eT d \ Y := by
    ext x
    simp
  rw [← sum_filter, hf]
  rfl

theorem Ze
    (d : SD G) (Y : Finset G) :
    Fintype.card G <= (zT d Y).card + (Y ∪ bT d).card +
      (fT d).card := by
  classical
  have cover : Finset.univ ⊆ (zT d Y ∪ (Y ∪ bT d)) ∪ fT d := by
    intro x _
    simp only [zT, fT, mem_union, mem_filter, mem_univ,
      true_and] 
    tauto
  simpa only [card_univ] using (Finset.card_le_card cover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))

theorem My (a : ℕ -> ℝ) (k L : ℕ) {θ K : ℝ}
    (bound μ : ℝ) (d : SD G) (Y : Finset G)
    (ha : ∀ j : ℕ, |a j| <= 1)
    (hn : k - d.2.2.1.card <= (sU d).card)
    (Ht : 0 < θ) (hT1 : θ <= 1) (hK : 1 <= K)
    (Hk : ∀ x : G, Sp (sU d).card (k - d.2.2.1.card)
      (rI d x).card θ <= K)
    (hO : ∀ x : G, x ∉ Y ∪ bT d -> x ∉ eT d ->
      0 <= pM a L θ (sC d x)
        (sU d).card (k - d.2.2.1.card) (rI d x).card)
    (Hr : ∀ x : G, sC d x = 0 ->
      μ <= pM a L θ (sC d x)
        (sU d).card (k - d.2.2.1.card) (rI d x).card) :
    μ * ((zT d Y).card : ℝ) - bound * ((Y ∪ bT d).card : ℝ) -
        aC L K * eO d Y L θ <=
      uM (sP k d) (mP a L θ bound d Y) := by
  classical
  have HR : (sP k d).Nonempty := en.mpr hn
  have hC : 0 <= aC L K := an L (by linarith)
  have Hw (x : G) :
      (if x ∈ zT d Y then μ else 0) -
          (if x ∈ Y ∪ bT d then bound else 0) -
          aC L K *
            (if x ∈ eT d \ Y then eF d L θ x else 0) <=
        uM (sP k d) (rV a L θ bound d Y x) := by
    by_cases hm : x ∈ Y ∪ bT d
    · have hz : x ∉ zT d Y := by
        intro hx
        exact (mem_filter.mp hx).2.1 hm
      rw [if_neg hz, if_pos hm, vA a k L θ bound d Y x HR hm]
      have he : 0 <= if x ∈ eT d \ Y then eF d L θ x else 0 := by
        split_ifs
        · exact eG d L Ht.le x
        · exact le_rfl
      nlinarith [mul_nonneg hC he]
    · by_cases hext : x ∈ eT d
      · have hcp : 0 < sC d x := eH d x hext
        have hz : x ∉ zT d Y := by simp [zT, Nat.ne_of_gt hcp]
        have Hy : x ∉ Y := fun hx => hm (mem_union_left _ hx)
        have he : x ∈ eT d \ Y := mem_sdiff.mpr ⟨hext, Hy⟩
        rw [if_neg hz, if_neg hm, if_pos he]
        simpa only [sub_zero, zero_sub, neg_mul] using
          va a k L bound d Y x ha hn Ht hT1 hK (Hk x) hm
      · have he : x ∉ eT d \ Y := fun hx => hext (mem_sdiff.mp hx).1
        rw [if_neg hm, if_neg he, mul_zero, sub_zero, sub_zero,
          rY a k L θ bound d Y x hn hm hext]
        by_cases hc : sC d x = 0
        · have hz : x ∈ zT d Y :=
            mem_filter.mpr ⟨mem_univ _, hm, hc⟩
          rw [if_pos hz]
          exact Hr x hc
        · have hz : x ∉ zT d Y := by simp [zT, hc]
          rw [if_neg hz]
          exact hO x hm hext
  have hsum := sum_le_sum (s:=Finset.univ) (fun x _ => Hw x)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ssi, sei,
    ← Us] at hsum
  change _ <= uM _ (fun B => mP a L θ bound d Y B)
  simpa only [mV] using hsum

theorem mq (a : ℕ -> ℝ) (k L : ℕ)
    {θ K base : ℝ} (bound : ℝ)
    (d : SD G) (Y : Finset G)
    (ha : ∀ j : ℕ, |a j| <= 1) (HB : 0 <= base)
    (hn : k - d.2.2.1.card <= (sU d).card)
    (Ht : 0 < θ) (hT1 : θ <= 1) (hK : 1 <= K)
    (Hk : ∀ x : G, Sp (sU d).card (k - d.2.2.1.card)
      (rI d x).card θ <= K)
    (hO : ∀ x : G, x ∉ Y ∪ bT d -> x ∉ eT d ->
      0 <= pM a L θ (sC d x)
        (sU d).card (k - d.2.2.1.card) (rI d x).card)
    (Hr : ∀ x : G, sC d x = 0 ->
      base / 2 <= pM a L θ (sC d x)
        (sU d).card (k - d.2.2.1.card) (rI d x).card)
    (Hx : ((Y ∪ bT d).card : ℝ) + ((fT d).card : ℝ) <=
      (Fintype.card G : ℝ) / 4)
    (Ho : bound * ((Y ∪ bT d).card : ℝ) +
      aC L K * eO d Y L θ <=
        base * (Fintype.card G : ℝ) / 8) :
    base * (Fintype.card G : ℝ) / 4 <=
      uM (sP k d) (mP a L θ bound d Y) := by
  have HR : (Fintype.card G : ℝ) <= ((zT d Y).card : ℝ) +
      ((Y ∪ bT d).card : ℝ) + ((fT d).card : ℝ) := by
    exact_mod_cast Ze d Y
  have hzero : (3 / 4 : ℝ) * (Fintype.card G : ℝ) <= ((zT d Y).card : ℝ) := by
    linarith
  have HT := mul_le_mul_of_nonneg_left hzero (div_nonneg HB (by norm_num : (0 : ℝ) <= 2))
  have Hn := My a k L bound (base / 2) d Y ha hn
    Ht hT1 hK Hk hO Hr
  nlinarith

end Ds

end Cm

end GS

end

end

end

end

section
open Finset (mem_filter mem_inter mem_powersetCard mem_range mem_sdiff mul_sum range
  single_le_sum sum_congr sum_const sum_filter sum_le_sum sum_nonneg)
section
section

noncomputable section

namespace GS

namespace Th

open scoped BigOperators Topology

open Filter PS SP

universe u

def CN (a : ℕ -> ℝ) (θ : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), a j * θ ^ (n - j) * (n.choose j : ℝ)

def Mp (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ) (r : ℕ) : ℝ :=
  ∑ n ∈ range (L + 1),
    CN a θ n * (1 - θ) ^ (r - n) * (r.choose n : ℝ)

def fC (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ) (n : ℕ) : ℝ :=
  CN a θ n * (1 - θ) ^ (L - n)

theorem Cz (a : ℕ -> ℝ) (n : ℕ) :
    CN a 0 n = a n := by
  unfold CN
  rw [Finset.sum_range_succ]
  have hz : (∑ j ∈ range n, a j * (0 : ℝ) ^ (n - j) * (n.choose j : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have Hn : n - j ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (mem_range.mp hj))
    simp [zero_pow Hn]
  simp [hz]

theorem Fz (a : ℕ -> ℝ) (L n : ℕ) :
    fC a L 0 n = a n := by
  simp [fC, Cz]

theorem mZ (a : ℕ -> ℝ) (L r : ℕ) :
    Mp a L 0 r = nV a L r := by
  simp [Mp, nV, Cz]

theorem Cw (a : ℕ -> ℝ) (n : ℕ) :
    Continuous (fun θ => CN a θ n) := by
  unfold CN
  fun_prop

theorem fA (a : ℕ -> ℝ) (L n : ℕ) :
    Continuous (fun θ => fC a L θ n) := by
  exact (Cw a n).mul
    ((continuous_const.sub continuous_id).pow _)

theorem cmP (a : ℕ -> ℝ) (L r : ℕ) :
    Continuous (fun θ => Mp a L θ r) := by
  unfold Mp
  apply continuous_finsetSum
  intro n _
  exact ((Cw a n).mul
    ((continuous_const.sub continuous_id).pow _)).mul continuous_const

theorem pmi (a : ℕ -> ℝ) (L n : ℕ) {θ : ℝ}
    (Ht : θ ≠ 0) (Hn : n <= L) :
    θ ^ n * iN a L θ n = CN a θ n := by
  rw [iN, Nv _ Hn]
  unfold nV CN
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have Hj : j <= n := Nat.le_of_lt_succ (mem_range.mp hj)
  calc
    θ ^ n * (a j * (θ⁻¹) ^ j * (n.choose j : ℝ)) =
        a j * (θ ^ n * (θ⁻¹) ^ j) * (n.choose j : ℝ) := by ring
    _ = _ := by rw [Pl θ Ht Hj]

theorem BR {α : Type u} [DecidableEq α]
    (T : Finset α) (θ : ℝ) (f : ℕ -> ℝ) :
    bm T θ (fun S => f S.card) =
      ∑ n ∈ range (T.card + 1),
        (T.card.choose n : ℝ) * (θ ^ n * (1 - θ) ^ (T.card - n) * f n) := by
  classical
  unfold bm
  calc
    (∑ S ∈ T.powerset, bW T S θ * f S.card) =
        ∑ S ∈ T.powerset,
          θ ^ S.card * (1 - θ) ^ (T.card - S.card) * f S.card := by
      apply sum_congr rfl
      intro S hS
      rw [bW, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS)]
    _ = _ := by
      rw [Finset.sum_powerset]
      apply sum_congr rfl
      intro n _
      simpa only [nsmul_eq_mul] using
        (Finset.sum_powersetCard n T
          (fun j => θ ^ j * (1 - θ) ^ (T.card - j) * f j))

theorem Be {α : Type u} [DecidableEq α]
    (T : Finset α) (a : ℕ -> ℝ) (L : ℕ) {θ : ℝ} (Ht : θ ≠ 0) :
    bm T θ (fun S => Cn a L θ S.card) =
      Mp a L θ T.card := by
  classical
  rw [BR, Mp]
  let term n := CN a θ n * (1-θ)^(T.card-n) * (T.card.choose n : ℝ)
  calc
    _ = ∑ n ∈ (range (T.card+1)).filter (fun n => n <= L), term n := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : n <= L
      · simp only [term,Cn,hn,if_true,← pmi a L n Ht hn]
        ring
      · simp [Cn, hn]
    _ = ∑ n ∈ (range (L+1)).filter (fun n => n <= T.card), term n := by
      congr 1
      ext n
      simp only [mem_filter,mem_range]
      omega
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases h : n <= T.card
      · simp [term,h]
      · simp [term,h,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

theorem mPf (a : ℕ -> ℝ) (L r : ℕ) (θ : ℝ) (Lr : L <= r) :
    Mp a L θ r =
      (1 - θ) ^ (r - L) * nV (fC a L θ) L r := by
  unfold Mp nV fC
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  have Hn : n <= L := Nat.le_of_lt_succ (mem_range.mp hn)
  have Ht : r - n = (r - L) + (L - n) := by omega
  rw [Ht, pow_add]
  ring

theorem ll {j L r : ℕ} (Hj : j < L) (Lr : L <= r) :
    ((r - L + 1 : ℕ) : ℝ) * (r.choose j : ℝ) <=
      ((j + 1 : ℕ) : ℝ) * (L.choose (j + 1) : ℝ) * (r.choose L : ℝ) := by
  have hdi : r - L + 1 <= r - j := by omega
  have Ht : (r.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      (r.choose j : ℝ) * ((r - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq r j
  calc
    ((r - L + 1 : ℕ) : ℝ) * (r.choose j : ℝ) <=
        ((r - j : ℕ) : ℝ) * (r.choose j : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdi) (Nat.cast_nonneg _)
    _ = ((j + 1 : ℕ) : ℝ) * (r.choose (j + 1) : ℝ) := by nlinarith [Ht]
    _ <= ((j + 1 : ℕ) : ℝ) *
        ((L.choose (j + 1) : ℝ) * (r.choose L : ℝ)) :=
      mul_le_mul_of_nonneg_left (MU (by omega) Lr) (Nat.cast_nonneg _)
    _ = _ := by ring

def lM (a : ℕ -> ℝ) (L : ℕ) : ℝ :=
  ∑ j ∈ range L,
    (|a j| + 1) * ((j + 1 : ℕ) : ℝ) * (L.choose (j + 1) : ℝ)

theorem nb
    (a b : ℕ -> ℝ) (L r : ℕ) {c : ℝ} (_hc : 0 < c) (Lr : L <= r)
    (Ht : b L <= -c)
    (hO : ∀ j ∈ range L, |b j| <= |a j| + 1)
    (hhM : lM a L <= ((r - L + 1 : ℕ) : ℝ) * c) :
    nV b L r <= 0 := by
  let q : ℝ := (r-L+1 : ℕ)
  have hq : 0 < q := by dsimp [q]; positivity
  have term (j : ℕ) (hj : j ∈ range L) :
      q * (b j * (r.choose j : ℝ)) <=
        ((|a j|+1) * (j+1 : ℕ) * (L.choose (j+1) : ℝ)) * (r.choose L : ℝ) := by
    calc
      _ = b j * (q * (r.choose j : ℝ)) := by ring
      _ <= (|a j|+1) * (((j+1:ℕ):ℝ) * (L.choose (j+1):ℝ) * (r.choose L:ℝ)) :=
        mul_le_mul ((le_abs_self _).trans (hO j hj))
          (ll (mem_range.mp hj) Lr) (by positivity) (by positivity)
      _ = _ := by ring
  have mass : lM a L + q*b L <= 0 := by
    nlinarith [mul_le_mul_of_nonneg_left Ht hq.le]
  apply nonpos_of_mul_nonpos_right (a:=q) _ hq
  rw [nV, Finset.sum_range_succ, mul_add, mul_sum]
  calc
    _ <= _ := add_le_add (sum_le_sum term) (le_refl (q*(b L*(r.choose L : ℝ))))
    _ = (lM a L + q * b L) * (r.choose L : ℝ) := by
      rw [lM, add_mul, Finset.sum_mul]
      ring
    _ <= 0 := mul_nonpos_of_nonpos_of_nonneg mass (Nat.cast_nonneg _)

theorem la (a : ℕ -> ℝ) (L : ℕ) (hO : a L < 0) :
    ∃ R : ℕ, L <= R /\
      ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ r : ℕ, R <= r ->
        nV (fC a L θ) L r <= 0 := by
  let c : ℝ := -(a L) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hga : a L < -c := by dsimp [c]; linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (lM a L / c)
  have Hn : lM a L <= (N : ℝ) * c := (div_le_iff₀ hc).mp hN
  have LI : Tendsto (fun θ => fC a L θ L)
      (𝓝 (0 : ℝ)) (𝓝 (a L)) := by
    simpa only [Fz] using
      ((fA a L L).continuousAt (x := (0 : ℝ))).tendsto
  have Hv : ∀ᶠ θ in 𝓝 (0 : ℝ), fC a L θ L <= -c :=
    (LI.eventually (eventually_lt_nhds hga)).mono (fun _ h => h.le)
  have HW : ∀ᶠ θ in 𝓝 (0 : ℝ),
      ∀ j ∈ range L, |fC a L θ j| <= |a j| + 1 := by
    apply (Filter.eventually_all_finset (range L)).2
    intro j _
    have Ht : Tendsto (fun θ => |fC a L θ j|)
        (𝓝 (0 : ℝ)) (𝓝 |a j|) := by
      simpa only [Fz] using
        (((fA a L j).abs).continuousAt (x := (0 : ℝ))).tendsto
    exact (Ht.eventually
      (eventually_lt_nhds (show |a j| < |a j| + 1 by linarith))).mono (fun _ h => h.le)
  refine ⟨L + N + 1, by omega, ?_⟩
  filter_upwards [Hv, HW] with θ HT Hw
  intro r hr
  apply nb a (fC a L θ) L r hc
    (by omega) HT Hw
  have Nr : (N : ℝ) <= ((r - L + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show N <= r - L + 1 by omega)
  exact Hn.trans (mul_le_mul_of_nonneg_right Nr hc.le)

theorem EM (a : ℕ -> ℝ) (L : ℕ)
    (HR : a 0 = 1) (Ht : a L < 0)
    (Hn : ∀ r : ℕ, 1 <= r -> nV a L r <= 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ in 𝓝 (0 : ℝ), θ <= 1 -> ∀ r : ℕ,
      Mp a L θ r <= (if r = 0 then 1 else 0) + ε := by
  obtain ⟨R, LR, hla⟩ := la a L Ht
  have hsm : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ r ∈ range R,
      Mp a L θ r < (if r = 0 then 1 else 0) + ε := by
    apply (Filter.eventually_all_finset (range R)).2
    intro r _
    have HB : nV a L r <= (if r = 0 then 1 else 0) := by
      by_cases hr : r = 0
      · subst r
        simp [PS.NN, HR]
      · simpa only [if_neg hr] using Hn r (Nat.one_le_iff_ne_zero.mpr hr)
    have Hst : nV a L r < (if r = 0 then 1 else 0) + ε := by linarith
    have HT : Tendsto (fun θ => Mp a L θ r)
        (𝓝 (0 : ℝ)) (𝓝 (nV a L r)) := by
      simpa only [mZ] using
        ((cmP a L r).continuousAt (x := (0 : ℝ))).tendsto
    exact HT.eventually (eventually_lt_nhds Hst)
  filter_upwards [hla, hsm] with θ hTA HN
  intro hT1 r
  by_cases hr : r < R
  · exact (HN r (mem_range.mpr hr)).le
  · have Hr : R <= r := Nat.le_of_not_gt hr
    rw [mPf a L r θ (LR.trans Hr)]
    have hno := mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (sub_nonneg.mpr hT1) (r - L)) (hTA r Hr)
    exact hno.trans (by split_ifs <;> linarith)

end Th

end GS

end

end

section

namespace GS.SE

open scoped BigOperators Pointwise Classical

open SP PS

universe u

section TA

variable {α : Type u} [DecidableEq α]

theorem MS (T : Finset α) (θ : ℝ) (f : Finset α -> ℝ) :
    bm T θ (fun S => (f S - bm T θ f) ^ 2) =
      bV T θ f := by
  rw [RS.MS, bV]
  ring

theorem sDS (T : Finset α) {θ a : ℝ}
    (Ht : 0 <= θ) (hT1 : θ <= 1) (ha : 0 <= a) (f : Finset α -> ℝ) :
    a ^ 2 * bm T θ
        (fun S => if a < |f S - bm T θ f| then 1 else 0) <=
      bV T θ f := by
  have Hn : ∀ S, S ⊆ T ->
      a ^ 2 * (if a < |f S - bm T θ f| then 1 else 0) <=
        (f S - bm T θ f) ^ 2 := by
    intro S _
    by_cases h : a < |f S - bm T θ f|
    · rw [if_pos h, mul_one]
      simpa only [sq_abs] using pow_le_pow_left₀ ha h.le 2
    · rw [if_neg h, mul_zero]
      exact sq_nonneg _
  have hm := Bm T Ht hT1 Hn
  simpa only [BM, MS] using hm

theorem sdt (T : Finset α) {θ a : ℝ}
    (Ht : 0 <= θ) (hT1 : θ <= 1) (ha : 0 < a) (f : Finset α -> ℝ) :
    bm T θ
        (fun S => if a < |f S - bm T θ f| then 1 else 0) <=
      bV T θ f / a ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  simpa only [mul_comm] using sDS T Ht hT1 ha.le f

theorem Up (T : Finset α) {θ a m : ℝ}
    (Ht : 0 <= θ) (hT1 : θ <= 1) (ha : 0 < a) (f : Finset α -> ℝ)
    (Hn : bm T θ f <= m) :
    bm T θ (fun S => if m + a < f S then 1 else 0) <=
      bV T θ f / a ^ 2 := by
  refine (Bm T Ht hT1 ?_).trans
    (sdt T Ht hT1 ha f)
  intro S _
  by_cases h : m + a < f S
  · have Hv : a < |f S - bm T θ f| := by
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    simp only [if_pos h, if_pos Hv, le_refl]
  · simp only [if_neg h]
    split_ifs <;> norm_num

end TA

end GS.SE

end

section

namespace GS.SE

open scoped BigOperators Pointwise Classical

open SP PS

universe u v

section PN

variable {α : Type u} [DecidableEq α]

theorem mfc (T : Finset α) (p : α -> Prop) [DecidablePred p]
    (θ : ℝ) (f : ℕ -> ℝ) :
    bm T θ (fun S => f (S.filter p).card) =
      bm (T.filter p) θ (fun S => f S.card) := by
  let W := T.filter p
  have Hw : W ⊆ T := Finset.filter_subset _ _
  have Ht (S : Finset α) (hS : S ⊆ T) : S.filter p = S \ (T \ W) := by
    ext t
    have hST : t ∈ S -> t ∈ T := fun h => hS h
    simp only [W, mem_filter, mem_sdiff]
    tauto
  calc
    _ = bm T θ (fun S => f (S \ (T \ W)).card) := by
      apply bc
      intro S hS
      rw [Ht S hS]
    _ = bm (T \ (T \ W)) θ (fun S => f S.card) :=
      bR T (T \ W) θ (fun S => f S.card)
    _ = _ := by rw [Finset.sdiff_sdiff_eq_self Hw]

end PN

section Fm

variable {G : Type v} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem fSm (a : ℕ -> ℝ) (L : ℕ) {θ ε : ℝ}
    (Ht : θ ≠ 0)
    (HR : ∀ r : ℕ, Th.Mp a L θ r <=
      (if r = 0 then 1 else 0) + ε) (A T : Finset G) :
    bm T θ (fS a L θ A) <=
      (Hs A T).card + ε * (Fintype.card G : ℝ) := by
  classical
  have Hr (x : G) :
      bm T θ (fun S => Cn a L θ (rC A S x)) <=
        (if rC A T x = 0 then 1 else 0) + ε := by
    change bm T θ
      (fun S => Cn a L θ (S.filter (fun t => x - t ∈ A)).card) <= _
    rw [mfc T (fun t => x - t ∈ A) θ (Cn a L θ),
      Th.Be _ a L Ht]
    exact HR (rC A T x)
  have hho : (∑ x : G, if rC A T x = 0 then (1 : ℝ) else 0) =
      ((Hs A T).card : ℝ) := by
    rw [← sum_filter, ← hZ]
    simp
  calc
    bm T θ (fS a L θ A) =
        ∑ x : G, bm T θ
          (fun S => Cn a L θ (rC A S x)) :=
      bs T θ Finset.univ _
    _ <= ∑ x : G, ((if rC A T x = 0 then 1 else 0) + ε) :=
      sum_le_sum (fun x _ => Hr x)
    _ = _ := by
      rw [Finset.sum_add_distrib, hho]
      simp only [sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem fSu (a : ℕ -> ℝ) (L : ℕ) {θ ε mr : ℝ}
    (Ht : 0 < θ) (hT1 : θ <= 1) (Hr : 0 < mr)
    (HR : ∀ r : ℕ, Th.Mp a L θ r <=
      (if r = 0 then 1 else 0) + ε) (A T : Finset G) :
    bm T θ (fun S => if
        (Hs A T).card + ε * (Fintype.card G : ℝ) + mr < fS a L θ A S
        then 1 else 0) <=
      ((T.card : ℝ) * θ * (1 - θ) *
        ((A.card : ℝ) * (2 * iB a L θ)) ^ 2) / mr ^ 2 := by
  exact (Up T Ht.le hT1 Hr (fS a L θ A)
    (fSm a L (ne_of_gt Ht) HR A T)).trans
    (div_le_div_of_nonneg_right (Fv a L Ht.le hT1 A T)
      (sq_nonneg _))

end Fm

section EN

variable {α : Type u} [DecidableEq α]

noncomputable def tC (t q : α) (F : Finset α) (L : ℕ)
    (θ : ℝ) (S : Finset α) : ℝ :=
  ∑ j ∈ range L, ∑ Q ∈ F.powersetCard j,
    if insert t (insert q Q) ⊆ S then (θ⁻¹) ^ (j + 1) else 0

theorem tn (t q : α) (F : Finset α) (L : ℕ)
    {θ : ℝ} (Ht : 0 <= θ) (S : Finset α) :
    0 <= tC t q F L θ S := by
  apply sum_nonneg
  intro j _
  apply sum_nonneg
  intro Q _
  split_ifs
  · exact pow_nonneg (inv_nonneg.mpr Ht) _
  · exact le_rfl

theorem tw (T F : Finset α) (t q : α)
    (ht : t ∈ T) (hq : q ∈ T) (hF : F ⊆ T)
    (htq : t ≠ q) (Ht : t ∉ F) (HQ : q ∉ F)
    (L : ℕ) {θ : ℝ} (hθ : θ ≠ 0) :
    bm T θ (tC t q F L θ) =
      θ * ∑ j ∈ range L, (F.card.choose j : ℝ) := by
  unfold tC
  rw [bs]
  calc
    (∑ j ∈ range L, bm T θ
        (fun S => ∑ Q ∈ F.powersetCard j,
          if insert t (insert q Q) ⊆ S then (θ⁻¹) ^ (j + 1) else 0)) =
        ∑ j ∈ range L, ∑ Q ∈ F.powersetCard j, θ := by
      apply sum_congr rfl
      intro j _
      rw [bs]
      apply sum_congr rfl
      intro Q hQ
      obtain ⟨Hq, Qc⟩ := mem_powersetCard.mp hQ
      have hqQ : q ∉ Q := fun h => HQ (Hq h)
      have HT : t ∉ insert q Q := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨htq, fun h => Ht (Hq h)⟩
      have HB : insert t (insert q Q) ⊆ T :=
        Finset.insert_subset_iff.mpr ⟨ht,
          Finset.insert_subset_iff.mpr ⟨hq, Hq.trans hF⟩⟩
      calc
        bm T θ
            (fun S => if insert t (insert q Q) ⊆ S then (θ⁻¹) ^ (j + 1) else 0) =
            (θ⁻¹) ^ (j + 1) * bm T θ
              (fun S => if insert t (insert q Q) ⊆ S then 1 else 0) := by
          rw [← BM]
          apply bc
          intro S _
          split_ifs <;> simp
        _ = (θ⁻¹) ^ (j + 1) * θ ^ (j + 2) := by
          rw [Bs HB, Finset.card_insert_of_notMem HT,
            Finset.card_insert_of_notMem hqQ, Qc]
        _ = θ := by
          rw [show j + 2 = (j + 1) + 1 by omega, pow_succ θ (j + 1),
            ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hθ, one_pow, one_mul]
    _ = θ * ∑ j ∈ range L, (F.card.choose j : ℝ) := by
      simp only [sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring

theorem iC (t q : α) (F S : Finset α)
    (L c : ℕ) {θ : ℝ} (Ht : 0 <= θ) (hc : 1 <= c) (hcL : c <= L)
    (ht : t ∈ S) (hq : q ∈ S) (Hr : c - 1 <= (F ∩ S).card) :
    (θ⁻¹) ^ c <= tC t q F L θ S := by
  obtain ⟨Q, hQ⟩ : ((F ∩ S).powersetCard (c - 1)).Nonempty :=
    Finset.powersetCard_nonempty.mpr Hr
  obtain ⟨Hq, Qc⟩ := mem_powersetCard.mp hQ
  have QF : Q ∈ F.powersetCard (c - 1) :=
    mem_powersetCard.mpr ⟨Hq.trans Finset.inter_subset_left, Qc⟩
  have HR : insert t (insert q Q) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨ht, Finset.insert_subset_iff.mpr
      ⟨hq, Hq.trans Finset.inter_subset_right⟩⟩
  have Hn : (θ⁻¹) ^ c <=
      ∑ Q' ∈ F.powersetCard (c - 1),
        if insert t (insert q Q') ⊆ S then (θ⁻¹) ^ ((c - 1) + 1) else 0 := by
    have hn (Q' : Finset α) (_ : Q' ∈ F.powersetCard (c - 1)) :
        0 <= (if insert t (insert q Q') ⊆ S then (θ⁻¹) ^ ((c - 1) + 1) else 0) := by
      split_ifs
      · exact pow_nonneg (inv_nonneg.mpr Ht) _
      · exact le_rfl
    simpa only [if_pos HR, Nat.sub_add_cancel hc] using
      (single_le_sum hn QF)
  unfold tC
  have Hj : c - 1 ∈ range L := mem_range.mpr (by omega)
  refine Hn.trans (single_le_sum
    (f := fun j => ∑ Q' ∈ F.powersetCard j,
      if insert t (insert q Q') ⊆ S then (θ⁻¹) ^ (j + 1) else 0) ?_ Hj)
  intro j _
  apply sum_nonneg
  intro Q' _
  split_ifs
  · exact pow_nonneg (inv_nonneg.mpr Ht) _
  · exact le_rfl

end EN

section AW

variable {G : Type v} [AddCommGroup G] [DecidableEq G]

def aI (A T D : Finset G) : Finset (G × G) :=
  (A.product T).filter (fun i => i.2 - i.1 ∈ D)

def eW (A T D : Finset G) : Finset (G × G × G) :=
  (T.product (aI A T D)).filter (fun i => i.2.1 + i.1 - i.2.2 ∉ A)

theorem mw (A T D : Finset G) (i : G × G × G) :
    i ∈ eW A T D ↔ i.1 ∈ T /\ i.2.1 ∈ A /\ i.2.2 ∈ T /\
      i.2.2 - i.2.1 ∈ D /\ i.2.1 + i.1 - i.2.2 ∉ A := by
  simp only [eW, aI, Finset.product_eq_sprod, mem_filter,
    Finset.mem_product]
  tauto

theorem caI (A T D : Finset G) :
    (aI A T D).card = ∑ u ∈ A, (RG.oS T D u).card := by
  simp only [aI, RG.oS,
    Finset.card_eq_sum_ones, sum_filter, Finset.product_eq_sprod, Finset.sum_product]

theorem Wi (A T D : Finset G) (K : ℕ)
    (hK : ∀ q ∈ T, rC A D q <= K) :
    (eW A T D).card <= K * T.card ^ 2 := by
  calc
    (eW A T D).card <= (T.product (aI A T D)).card :=
      Finset.card_filter_le _ _
    _ = T.card * ∑ u ∈ A, (RG.oS T D u).card := by
      rw [Finset.product_eq_sprod, Finset.card_product, caI]
    _ <= T.card * (T.card * K) :=
      Nat.mul_le_mul_left _ (RG.SU hK)
    _ = K * T.card ^ 2 := by ring

def wR (A T : Finset G) (i : G × G × G) : Finset G :=
  T.filter (fun r => i.2.1 + i.1 - r ∈ A)

def wF (A T : Finset G) (i : G × G × G) : Finset G :=
  wR A T i \ {i.1}

theorem wg (A T D : Finset G) (i : G × G × G)
    (hi : i ∈ eW A T D) :
    i.1 ∈ T /\ i.2.2 ∈ T /\ wF A T i ⊆ T /\
      i.1 ≠ i.2.2 /\ i.1 ∉ wF A T i /\ i.2.2 ∉ wF A T i := by
  obtain ⟨ht, hu, hq, hD, Hq⟩ := (mw A T D i).mp hi
  have Ht : i.1 ≠ i.2.2 := by
    intro h
    apply Hq
    simpa only [h, add_sub_cancel_right] using hu
  refine ⟨ht, hq, Finset.sdiff_subset.trans (Finset.filter_subset _ _), Ht, ?_, ?_⟩
  · simp [wF]
  · intro h
    exact Hq (mem_filter.mp (mem_sdiff.mp h).1).2

def eo (A T D X : Finset G) : Finset (G × G × G) :=
  (eW A T D).filter (fun i => i.2.1 + i.1 ∉ X)

noncomputable def tO (A T D X : Finset G) (L : ℕ)
    (θ : ℝ) (S : Finset G) : ℝ :=
  ∑ i ∈ eo A T D X,
    tC i.1 i.2.2 (wF A T i) L θ S

theorem tN (A T D X : Finset G) (L : ℕ)
    {θ : ℝ} (Ht : 0 <= θ) (S : Finset G) :
    0 <= tO A T D X L θ S := by
  exact sum_nonneg (fun i _ => tn _ _ _ _ Ht S)

theorem wI (A T D : Finset G) (i : G × G × G)
    (hi : i ∈ eW A T D) (M : ℕ)
    (hM : rC A T (i.2.1 + i.1) <= M) :
    (wF A T i).card <= M - 1 := by
  have Ht : i.1 ∈ wR A T i := by
    obtain ⟨ht, hu, hq, hD, Hq⟩ := (mw A T D i).mp hi
    exact mem_filter.mpr ⟨ht, by simpa only [add_sub_cancel_right] using hu⟩
  have Hr := Finset.card_sdiff_add_card_eq_card
    (Finset.singleton_subset_iff.mpr Ht)
  change (wR A T i).card <= M at hM
  change (wR A T i \ {i.1}).card <= M - 1
  simp only [Finset.card_singleton] at Hr
  omega

theorem Ou (A T D X : Finset G) (L K M : ℕ)
    {θ : ℝ} (Ht : 0 < θ)
    (hK : ∀ q ∈ T, rC A D q <= K)
    (hM : ∀ x : G, x ∉ X -> rC A T x <= M) :
    bm T θ (tO A T D X L θ) <=
      (K : ℝ) * (T.card : ℝ) ^ 2 * θ *
        ∑ j ∈ range L, ((M - 1).choose j : ℝ) := by
  unfold tO
  rw [bs]
  have HT : 0 <= θ * ∑ j ∈ range L, ((M - 1).choose j : ℝ) :=
    mul_nonneg Ht.le (sum_nonneg (fun j _ => Nat.cast_nonneg _))
  calc
    (∑ i ∈ eo A T D X,
        bm T θ (tC i.1 i.2.2 (wF A T i) L θ))
        <= ∑ _i ∈ eo A T D X,
          θ * ∑ j ∈ range L, ((M - 1).choose j : ℝ) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi, hx⟩ := mem_filter.mp hi
      obtain ⟨ht, hq, hF, HQ, htF, Hq⟩ := wg A T D i hi
      rw [tw T (wF A T i) i.1 i.2.2 ht hq hF HQ htF Hq
        L (ne_of_gt Ht)]
      apply mul_le_mul_of_nonneg_left _ Ht.le
      apply sum_le_sum
      intro j _
      exact_mod_cast Nat.choose_le_choose j (wI A T D i hi M
        (hM _ hx))
    _ = ((eo A T D X).card : ℝ) *
        (θ * ∑ j ∈ range L, ((M - 1).choose j : ℝ)) := by
      simp only [sum_const, nsmul_eq_mul]
    _ <= ((K * T.card ^ 2 : ℕ) : ℝ) *
        (θ * ∑ j ∈ range L, ((M - 1).choose j : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ HT
      exact_mod_cast (Finset.card_filter_le _ _).trans (Wi A T D K hK)
    _ = _ := by push_cast; ring

end AW

section dc

variable {G : Type v} [AddCommGroup G] [DecidableEq G] [Fintype G]

open DP SM

theorem eeW (A E0 T S D : Finset G) (hS : S ⊆ T)
    (x : G) (hx : x ∈ eT (D, E0, pI A E0 S D, S)) :
    ∃ i ∈ eW (A \ E0) T D,
      i.2.1 + i.1 = x /\ i.1 ∈ S /\ i.2.2 ∈ S /\
      sC (D, E0, pI A E0 S D, S) x - 1 <=
        (wF (A \ E0) T i ∩ S).card := by
  classical
  let d := (D, E0, pI A E0 S D, S)
  obtain ⟨t, ht, q, hq, hD, hnot⟩ := (mem_filter.mp hx).2
  have Ht : t ∈ S := ((mf d x t).mp ht).1
  have htu : x - t ∈ A \ E0 := by
    have h := ((mf d x t).mp ht).2
    rw [Si] at h
    exact (mem_inter.mp h).1
  have Hq : x - q ∉ A \ E0 := by
    intro Hq
    apply hnot
    rw [Si]
    refine mem_inter.mpr ⟨Hq, ?_⟩
    exact Finset.mem_sub.mpr ⟨t, Ht, q - (x - t), hD, by abel⟩
  let i : G × G × G := (t, x - t, q)
  have hi : i ∈ eW (A \ E0) T D := by
    apply (mw _ _ _ _).mpr
    refine ⟨hS Ht, htu, hS hq, hD, ?_⟩
    simpa only [i, sub_add_cancel] using Hq
  refine ⟨i, hi, by simp [i], Ht, hq, ?_⟩
  have HB : Fs d x \ {t} ⊆ wF (A \ E0) T i ∩ S := by
    intro r hr
    obtain ⟨hrF, HT⟩ := mem_sdiff.mp hr
    obtain ⟨hrS, HR⟩ := (mf d x r).mp hrF
    rw [Si] at HR
    refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨?_, HT⟩, hrS⟩
    apply mem_filter.mpr
    exact ⟨hS hrS, by simpa only [i, sub_add_cancel] using (mem_inter.mp HR).1⟩
  have Hr := Finset.card_sdiff_add_card_eq_card
    (Finset.singleton_subset_iff.mpr ht)
  rw [Finset.card_singleton, cf] at Hr
  change (Fs d x \ {t}).card + 1 = sC d x at Hr
  have hle := Finset.card_le_card HB
  change sC d x - 1 <= _
  omega

theorem aO
    (A E0 T S D X : Finset G) (hS : S ⊆ T) (L : ℕ) {θ : ℝ} (Ht : 0 <= θ) :
    (∑ x ∈ eT (D, E0, pI A E0 S D, S) \ X,
      if sC (D, E0, pI A E0 S D, S) x <= L then
        (θ⁻¹) ^ sC (D, E0, pI A E0 S D, S) x else 0) <=
      tO (A \ E0) T D X L θ S := by
  classical
  let d := (D, E0, pI A E0 S D, S)
  let I := eo (A \ E0) T D X
  let w : G × G × G -> ℝ := fun i =>
    tC i.1 i.2.2 (wF (A \ E0) T i) L θ S
  have hw (i : G × G × G) : 0 <= w i := tn _ _ _ _ Ht S
  change (∑ x ∈ eT d \ X,
    if sC d x <= L then (θ⁻¹) ^ sC d x else 0) <= ∑ i ∈ I, w i
  calc
    _ <= ∑ x ∈ eT d \ X, ∑ i ∈ I with i.2.1 + i.1 = x, w i := by
      apply sum_le_sum
      intro x hx
      obtain ⟨HX, hxX⟩ := mem_sdiff.mp hx
      by_cases hcL : sC d x <= L
      · rw [if_pos hcL]
        obtain ⟨i, hi, Hx, ht, hq, Hr⟩ :=
          eeW A E0 T S D hS x HX
        have hiI : i ∈ I := mem_filter.mpr ⟨hi, by simpa only [Hx] using hxX⟩
        have Hy : (θ⁻¹) ^ sC d x <= w i :=
          iC _ _ _ _ _ _ Ht
            (eH d x HX) hcL ht hq Hr
        exact Hy.trans (single_le_sum (fun i _ => hw i)
          (mem_filter.mpr ⟨hiI, Hx⟩))
      · rw [if_neg hcL]
        exact sum_nonneg (fun i _ => hw i)
    _ <= _ := Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg
      (fun _ _ => sum_nonneg (fun i _ => hw i))

end dc

end GS.SE

end

end

end

section
namespace GC
open Filter Topology gp gs GS
open rb SI
noncomputable section

theorem tP {k : ℕ} (d : ℕ) {L : ℕ} (hL : 2 <= L) (hk : 1 <= k) :
    0 < rt d L k := by
  have hm := zero_lt_one.trans_le (Mo hL hk)
  have Hk : (0:ℝ) < k := by exact_mod_cast hk
  unfold rt ro
  positivity

theorem du {d L k h r : ℕ} (hL : 2 <= L) (hk : 1 <= k) (hh : h <= L) (hr : r <= h) :
    rB (d*k) (oC k) (cC k) (M L k) h (theta L k) r <=
      (d+L+1:ℕ)*(k:ℝ)*(M L k:ℝ)^L := by
  let m := M L k
  let x := (k:ℝ)^(3/4:ℝ)
  have Hk : (1:ℝ) <= k := by exact_mod_cast hk
  have HK : (0:ℝ) < k := zero_lt_one.trans_le Hk
  have hx : 1 <= x := Real.one_le_rpow Hk (by norm_num)
  have hq : (oC k:ℝ) <= x := Nat.floor_le (by positivity)
  have hj : (cC k:ℝ) <= x := (Nat.floor_le (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le Hk (by norm_num : (1/16:ℝ) <= 3/4))
  have hm : (1:ℝ) <= m := Mo hL hk
  have hc (s i : ℕ) (hi : i <= L) : ((m-s).choose i : ℝ) <= (m:ℝ)^L := by
    exact_mod_cast (Nat.choose_le_pow (m-s) i).trans ((Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans
      (Nat.pow_le_pow_right (by exact_mod_cast hm) hi))
  unfold rB Rb
  by_cases hr0 : r=0
  · subst r
    simp only [pow_zero, inv_one, one_mul, if_true, Nat.cast_mul]
    gcongr
    · exact_mod_cast (show d <= d+L+1 by omega)
    · exact hc _ _ (by omega)
  simp only [if_neg hr0, if_pos hr, Nat.cast_add, Nat.cast_mul]
  have HT : ((theta L k)^r)⁻¹ <= (k:ℝ)^(1/4:ℝ) := by
    rw [theta, ← Real.rpow_mul_natCast HK.le, ← Real.rpow_neg HK.le]
    apply Real.rpow_le_rpow_of_exponent_le Hk
    have := mul_le_mul_of_nonneg_left (show (r:ℝ) <= L by exact_mod_cast hr.trans hh) (gT hL).sT.le
    linarith [su hL]
  have Ht : ((if r < h then (if r = 1 then oC k else cC k) *
      (m - (r+1)).choose (h-(r+1)) else 0 : ℕ):ℝ) <= x*(m:ℝ)^L := by
    by_cases Hr : r < h
    · rw [if_pos Hr,Nat.cast_mul]
      apply mul_le_mul _ (hc _ _ (by omega)) (Nat.cast_nonneg _) (zero_le_one.trans hx)
      split_ifs <;> assumption
    · rw [if_neg Hr,Nat.cast_zero]
      exact mul_nonneg (zero_le_one.trans hx) (by positivity)
  have Hx : (r:ℝ) <= L*x := by
    exact (show (r:ℝ) <= L by exact_mod_cast hr.trans hh).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hx)
  have HR : (k:ℝ)^(1/4:ℝ) * x = k := by
    dsimp [x]
    rw [← Real.rpow_add HK]
    norm_num
  calc
    _ <= (k:ℝ)^(1/4:ℝ) * (L*x*(m:ℝ)^L + x*(m:ℝ)^L) := by
      apply mul_le_mul HT (add_le_add (mul_le_mul Hx (hc _ _ (by omega))
        (Nat.cast_nonneg _) (by positivity)) Ht) (by positivity) (by positivity)
    _ = ((L:ℝ)+1)*((k:ℝ)^(1/4:ℝ)*x)*(m:ℝ)^L := by ring
    _ <= _ := by rw [HR]; push_cast; gcongr; linarith

theorem Ib (d : ℕ) {L k : ℕ} (hL : 2 <= L) (hk : 1 <= k) :
    ib L (M L k) (oC k) (cC k) (d*k) (moment L)
      (theta L k) 2 (fun _ => rt d L k) <= (L:ℝ) * ((M L k:ℝ)⁻¹)^(moment L) := by
  have hm := zero_lt_one.trans_le (Mo hL hk)
  have Hk : (0:ℝ) < k := by exact_mod_cast hk
  have ht := tP d hL hk
  unfold ib
  calc
    _ <= ∑ _j ∈ Finset.range L, ((M L k:ℝ)⁻¹)^(moment L) := by
      apply Finset.sum_le_sum
      intro j hj
      have Hj : j+1 <= L := Finset.mem_range.mp hj
      have nonneg (r : ℕ) := RS.rn (d*k) (oC k) (cC k) (M L k)
        (j+1) r (Real.rpow_nonneg (Nat.cast_nonneg k) (-es L))
      apply pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun r _ =>
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (nonneg r))) ht.le)
      apply (div_le_iff₀ ht).2
      calc
        _ <= ∑ _r ∈ Finset.range (j+1+1), (2:ℝ)^(L*moment L) *
            (2*((d+L+1:ℕ)*(k:ℝ)*(M L k:ℝ)^L)) := by
          apply Finset.sum_le_sum
          intro r hr
          have hch : (((j+1)*moment L).choose r : ℝ) <= (2:ℝ)^(L*moment L) := by
            exact_mod_cast (Nat.choose_le_two_pow _ _).trans
              (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ Hj))
          have Hr := du (d:=d) (k:=k) hL hk Hj (show r <= j+1 from Nat.le_of_lt_succ (Finset.mem_range.mp hr))
          have hn := RS.rn (d*k) (oC k) (cC k) (M L k)
            (j+1) r (Real.rpow_nonneg (Nat.cast_nonneg k) (-es L))
          exact mul_le_mul hch (mul_le_mul_of_nonneg_left Hr (by norm_num)) (by positivity) (by positivity)
        _ <= ((L+1:ℕ):ℝ) * ((2:ℝ)^(L*moment L) * (2*((d+L+1:ℕ)*(k:ℝ)*(M L k:ℝ)^L))) := by
          simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
          gcongr
        _ = _ := by unfold rt ro; rw [pow_succ]; field_simp
    _ = _ := by simp

theorem EI (d : ℕ) {L : ℕ} (hL : 2 <= L) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ)*ib L (M L k) (oC k) (cC k)
      (d*k) (moment L) (theta L k) 2 (fun _ => rt d L k) <= 1/10 := by
  have hα := (gT hL).aP
  have hz : 1 < alpha L * moment L := by
    have h := Nat.le_ceil (2 / alpha L)
    have hh := (div_le_iff₀ hα).mp h
    unfold moment; push_cast; linarith
  have he := ((oo.mul (po (-alpha L * moment L))).scale L).small
    (b := 0) (by linarith) (c := 1/10) (by norm_num)
  filter_upwards [he,eventually_ge_atTop 1] with k h hk
  have hp := Real.rpow_pos_of_pos (by exact_mod_cast hk : (0:ℝ)<k) (alpha L)
  have hinv := (inv_le_inv₀ (hp.trans_le (Mb hL hk).1) hp).2 (Mb hL hk).1
  rw [Real.rpow_zero,mul_one,Real.rpow_mul_natCast (Nat.cast_nonneg k),Real.rpow_neg (Nat.cast_nonneg k)] at h
  calc
    _ <= (k:ℝ) * (L * ((M L k : ℝ)⁻¹) ^ moment L) := mul_le_mul_of_nonneg_left (Ib d hL hk) (Nat.cast_nonneg _)
    _ <= (k:ℝ) * (L * (((k:ℝ)^alpha L)⁻¹) ^ moment L) := by gcongr
    _ <= _ := by linarith

end
end GC

end


section
open Finset (mem_filter mem_range sum_congr)
section
section

namespace GS.SA

open scoped BigOperators Pointwise

open DP SM SP OG

universe u v

section ZW

variable {α : Type u} {ι : Type v}

theorem SF (I : Finset ι) (p : ι -> Prop)
    [DecidablePred p] (f : ι -> ℝ)
    (hzero : ∀ i ∈ I, ¬ p i -> f i = 0) :
    (∑ i ∈ I.filter p, f i) = ∑ i ∈ I, f i := by
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro i hi
  by_cases hp : p i
  · simp only [if_pos hp]
  · simp only [if_neg hp, hzero i hi hp]

theorem FI (I : Finset ι) (support : ι -> Finset α)
    (weight : ι -> ℝ) (p : ι -> Prop) [DecidablePred p]
    (hzero : ∀ i ∈ I, ¬ p i -> weight i = 0) (B : Finset α) :
    cS (I.filter p) support weight B = cS I support weight B := by
  classical
  unfold cS
  apply SF
  intro i hi hp
  rw [hzero i hi hp]
  simp

theorem Wo [DecidableEq α]
    (I : Finset ι) (support : ι -> Finset α) (weight : ι -> ℝ)
    (p : ι -> Prop) [DecidablePred p]
    (hzero : ∀ i ∈ I, ¬ p i -> weight i = 0) (ρ : ℝ) :
    WC.wO (I.filter p) support weight ρ =
      WC.wO I support weight ρ := by
  classical
  rw [WC.wS, WC.wS]
  calc
    _ = ∑ i ∈ I.filter p, ∑ j ∈ I,
        if Disjoint (support i) (support j) then 0 else
          weight i * weight j * ρ ^ (support i ∪ support j).card := by
      apply sum_congr rfl
      intro i hi
      apply SF
      intro j hj hp
      rw [hzero j hj hp]
      simp
    _ = _ := by
      apply SF
      intro i hi hp
      rw [hzero i hi hp]
      simp

end ZW

section At

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem Fd
    (d : SD G) :
    Disjoint (ss d) (sU d) :=
  Finset.disjoint_of_subset_left Finset.sdiff_subset
    (pU Finset.univ d.2.2.1 (sF d))

theorem pw (a : ℕ -> ℝ) (θ : ℝ)
    (d : SD G) (X : Finset G)
    (i : G × Finset G) (hi : i.1 ∈ X) : pW a θ d X i = 0 := by
  simp [pW, sw, Finset.mem_union_left _ hi]

theorem nM (a : ℕ -> ℝ) (θ : ℝ)
    (d : SD G) (X : Finset G)
    (i : G × Finset G) (hi : i.1 ∈ X) : nW a θ d X i = 0 := by
  simp [nW, sw, Finset.mem_union_left _ hi]

theorem CK (L : ℕ)
    (d : SD G)
    (weight : G × Finset G -> ℝ) (B : Finset G) :
    cS (nL d L) Prod.snd weight B =
      ∑ b ∈ pB L,
        cS (pL d L b.1 b.2) Prod.snd weight B := by
  classical
  let f : G × Finset G -> ℕ × ℕ := fun i => (sC d i.1, i.2.card)
  have hma : ∀ i ∈ nL d L, f i ∈ pB L := by
    intro i hi
    obtain ⟨hU, Hr, hpo, hbound⟩ := (mn d L i).mp hi
    apply (mb L (f i)).mpr
    dsimp [f]
    exact ⟨mem_range.mpr (by omega), mem_range.mpr (by omega), hpo, hbound⟩
  have hf (b : ℕ × ℕ) :
      (nL d L).filter (fun i => f i = b) =
        pL d L b.1 b.2 := by
    ext i
    simp [f, pL, Prod.ext_iff]
  unfold cS
  rw [← Finset.sum_fiberwise_of_maps_to hma]
  apply sum_congr rfl
  intro b hb
  rw [hf]

theorem oL (L c j : ℕ)
    (d : SD G) (X : Finset G)
    (i : G × Finset G)
    (hi : i ∈ (pL d L c j).filter (fun i => i.1 ∉ X)) :
    i.1 ∈ (Finset.univ \ X) /\ rC (ss d) d.2.2.2 i.1 = c /\
      i.2 ⊆ sU d /\ mS i.1 i.2 ⊆ d.2.2.2 /\ i.2.card = j := by
  obtain ⟨Hk, Hx⟩ := mem_filter.mp hi
  obtain ⟨HB, hc, hj⟩ := mem_filter.mp Hk
  exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Hx⟩, hc,
    LS d L i HB, LM d L i HB, hj⟩

theorem Bg (A T X : Finset G) (k L c j : ℕ)
    (d : SD G)
    (weight : G × Finset G -> ℝ)
    (hPA : ss d ⊆ A) (Ht : d.2.2.2 ⊆ T)
    (hn : k - d.2.2.1.card <= (sU d).card)
    {θ K Rx M : ℝ} (hθ : 0 <= θ) (hK : 0 <= K)
    (Hx : ((k - d.2.2.1.card : ℕ) : ℝ) / ((sU d).card : ℝ) <= Rx)
    (hzero : ∀ i, i.1 ∈ X -> weight i = 0)
    (Hw : ∀ i ∈ pL d L c j,
      0 <= weight i /\ weight i <= K / θ ^ (c + j))
    (HR : mM A T (Finset.univ \ X) c j θ K Rx d.2.2.2 <= M) :
    uM (sP k d)
      (cS (pL d L c j) Prod.snd weight) <= M := by
  classical
  let I := (pL d L c j).filter (fun i => i.1 ∉ X)
  have Hv : cS I Prod.snd weight =
      cS (pL d L c j) Prod.snd weight := by
    funext B
    apply FI
    intro i hi Hk
    exact hzero i (Classical.not_not.mp Hk)
  have HB := oL L c j d X
  have Hr := ag A T (Finset.univ \ X)
    (ss d) (sU d) d.2.2.2 c j hPA Ht
    (Fd d) I weight hθ hK
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) Hx
    HB (fun i hi => (Hw i (mem_filter.mp hi).1).2) HR
  rw [← Hv]
  exact (WC.eB
    (sU d) (k - d.2.2.1.card) hn I Prod.snd weight
    (fun i hi => (HB i hi).2.2.1)
    (fun i hi => (Hw i (mem_filter.mp hi).1).1)).trans Hr

theorem BG (A T X : Finset G) (k L c j : ℕ)
    (d : SD G)
    (weight : G × Finset G -> ℝ)
    (hPA : ss d ⊆ A) (Ht : d.2.2.2 ⊆ T)
    {θ K Rx D : ℝ} (hθ : 0 <= θ) (hK : 0 <= K)
    (Hx : ((k - d.2.2.1.card : ℕ) : ℝ) / ((sU d).card : ℝ) <= Rx)
    (hzero : ∀ i, i.1 ∈ X -> weight i = 0)
    (Hw : ∀ i ∈ pL d L c j,
      0 <= weight i /\ weight i <= K / θ ^ (c + j))
    (Hr : oM A T (Finset.univ \ X) c j θ K Rx d.2.2.2 <= D) :
    WC.wO (pL d L c j) Prod.snd weight
      (((k - d.2.2.1.card : ℕ) : ℝ) / ((sU d).card : ℝ)) <= D := by
  classical
  let I := (pL d L c j).filter (fun i => i.1 ∉ X)
  have HR : WC.wO I Prod.snd weight
      (((k - d.2.2.1.card : ℕ) : ℝ) / ((sU d).card : ℝ)) =
      WC.wO (pL d L c j) Prod.snd weight
        (((k - d.2.2.1.card : ℕ) : ℝ) / ((sU d).card : ℝ)) := by
    apply Wo
    intro i hi Hk
    exact hzero i (Classical.not_not.mp Hk)
  rw [← HR]
  exact aG A T (Finset.univ \ X)
    (ss d) (sU d) d.2.2.2 c j hPA Ht
    (Fd d) I weight hθ hK
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) Hx
    (oL L c j d X)
    (fun i hi => Hw i (mem_filter.mp hi).1) Hr

theorem PL (k L : ℕ)
    (d : SD G)
    (weight : G × Finset G -> ℝ) {M : ℝ} (hM : 0 <= M)
    (HB : ∀ b ∈ pB L,
      uM (sP k d)
        (cS (pL d L b.1 b.2) Prod.snd weight) <= M) :
    uM (sP k d) (cS (nL d L) Prod.snd weight) <=
      (((L + 1) ^ 2 : ℕ) : ℝ) * M := by
  change uM (sP k d)
    (fun B => cS (nL d L) Prod.snd weight B) <= _
  simp_rw [CK]
  rw [Us]
  calc
    _ <= ∑ _b ∈ pB L, M := Finset.sum_le_sum HB
    _ = ((pB L).card : ℝ) * M := by simp
    _ <= _ := mul_le_mul_of_nonneg_right (by exact_mod_cast pl L) hM

theorem Og
    (a : ℕ -> ℝ) (A T X : Finset G) (k L : ℕ)
    (d : SD G)
    (hPA : ss d ⊆ A) (Ht : d.2.2.2 ⊆ T)
    (hn : k - d.2.2.1.card <= (sU d).card)
    {θ K Rx M D : ℝ} (hθ : 0 <= θ) (hK : 0 <= K) (hM : 0 <= M)
    (Hx : ((k - d.2.2.1.card : ℕ) : ℝ) / ((sU d).card : ℝ) <= Rx)
    (hco : ∀ c j : ℕ, c + j <= L ->
      |PS.Sc a θ c j| <= K / θ ^ (c + j))
    (Hr : ∀ b ∈ pB L,
      mM A T (Finset.univ \ X) b.1 b.2 θ K Rx d.2.2.2 <= M /\
      oM A T (Finset.univ \ X) b.1 b.2 θ K Rx d.2.2.2 <= D) :
    oG a k L θ ((((L + 1) ^ 2 : ℕ) : ℝ) * M) D d X := by
  classical
  have Hw (c j : ℕ) (Hj : c + j <= L)
      (i : G × Finset G) (hi : i ∈ pL d L c j) :
      0 <= pW a θ d X i /\ pW a θ d X i <= K / θ ^ (c + j) := by
    obtain ⟨HB, hc, hj⟩ := mem_filter.mp hi
    refine ⟨Pn a θ d X i, ?_⟩
    apply (Pw a θ d X i).trans
    rw [hc, hj]
    exact hco c j Hj
  have Hn (c j : ℕ) (Hj : c + j <= L)
      (i : G × Finset G) (hi : i ∈ pL d L c j) :
      0 <= nW a θ d X i /\ nW a θ d X i <= K / θ ^ (c + j) := by
    obtain ⟨HB, hc, hj⟩ := mem_filter.mp hi
    refine ⟨nn a θ d X i, ?_⟩
    apply (Nw a θ d X i).trans
    rw [hc, hj]
    exact hco c j Hj
  refine ⟨?_, ?_, ?_⟩
  · apply PL k L d (pW a θ d X) hM
    intro b hb
    exact Bg A T X k L b.1 b.2 d (pW a θ d X)
      hPA Ht hn hθ hK Hx (pw a θ d X)
      (Hw b.1 b.2 ((mb L b).mp hb).2.2.2) (Hr b hb).1
  · apply PL k L d (nW a θ d X) hM
    intro b hb
    exact Bg A T X k L b.1 b.2 d (nW a θ d X)
      hPA Ht hn hθ hK Hx (nM a θ d X)
      (Hn b.1 b.2 ((mb L b).mp hb).2.2.2) (Hr b hb).1
  · intro c hc j hj HJ Hj
    have hb : (c, j) ∈ pB L :=
      (mb L (c, j)).mpr ⟨hc, hj, HJ, Hj⟩
    exact BG A T X k L c j d (pW a θ d X)
      hPA Ht hθ hK Hx (pw a θ d X)
      (Hw c j Hj) (Hr (c, j) hb).2

end At

end GS.SA

end

end

end

section
namespace GC
open gp gs GS GS.OG
open SM Filter
noncomputable section

def dC (d : ℕ) : ℝ := 2*d+1
def collision (d L : ℕ) : ℝ := L*(d:ℝ)^2 + 2*(L:ℝ)^2*d + 4*(2*(L:ℝ)^2+1)
def Pm (d L : ℕ) := aM L * dC d ^ L
def mC (d L : ℕ) := (blocks L : ℝ) * Pm d L
def oc (d L : ℕ) := (aM L)^2 * (2:ℝ)^L *
  ((L+1:ℕ) * dC d ^ (2*L)) * (4*(L:ℝ)*d + collision d L)

theorem pe (d L : ℕ) : 0 < Pm d L := by unfold Pm aM dC; positivity
theorem OP (d L : ℕ) : 0 < oc d L := by
  unfold oc collision dC aM
  positivity

theorem ga {L : ℕ} (hL : 2 <= L) :
    ∀ᶠ k : ℕ in atTop, ((theta L k)⁻¹)^(2*L) * ((cC k : ℝ)+1) <= k := by
  have h := ((iO L).pow (2*L)).mul
    ((fo (1/16)).add ((cco 1).raise (by norm_num : (0:ℝ) <= 1/16)))
  simpa only [Real.rpow_one,one_mul,cC] using
    h.small (b := 1) (by push_cast; linarith [su hL]) (c := 1) zero_lt_one

theorem bk (d L k p a z m J c j : ℕ) (θ : ℝ)
    (hk : 0 < k) (ha : a <= k) (hz : z <= p) (hp : p <= 4*k^2) (hm : m <= d*k)
    (hM : (1:ℝ) <= M L k) (Hj : c+j <= L) (Ht : 0 < θ) (hT1 : θ <= 1)
    (hgate : (θ⁻¹)^(2*L)*((J:ℝ)+1) <= k) :
    (z:ℝ) * (M L k:ℝ)^c * aM L * ((m:ℝ)*(2/k))^j <=
        Pm d L * p * (M L k : ℝ)^L /\
    Ob a z m c j (M L k) J θ (aM L) (2/k) <=
        oc d L * (k:ℝ)^3 * (M L k : ℝ)^(2*L) := by
  have Hk : (0:ℝ) < k := by exact_mod_cast hk
  have hm' : (m:ℝ) <= d*(k:ℝ) := by exact_mod_cast hm
  have hz' : (z:ℝ) <= 4*(k:ℝ)^2 := by exact_mod_cast hz.trans hp
  have ha' : (a:ℝ) <= k := by exact_mod_cast ha
  have HJ : (j:ℝ) <= L := by exact_mod_cast (show j <= L by omega)
  have hD : (1:ℝ) <= dC d := by unfold dC; linarith [Nat.cast_nonneg d (α:=ℝ)]
  have Hr : (m:ℝ)*(2/k) <= dC d := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ Hk).2
    unfold dC
    nlinarith
  have Hn {i n : ℕ} (HN : i <= n) :
      ((m:ℝ)*(2/k))^i <= dC d ^ n :=
    (pow_le_pow_left₀ (by positivity) Hr i).trans (pow_le_pow_right₀ hD HN)
  constructor
  · calc
      _ <= (p:ℝ) * (M L k:ℝ)^L * aM L * dC d ^ L := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul (by exact_mod_cast hz) (pow_le_pow_right₀ hM (by omega)) (by positivity)
            (Nat.cast_nonneg p)) (by positivity)) (Hn (by omega)) (by positivity) (by positivity)
      _ = _ := by unfold Pm; ring
  have hs : (∑ u ∈ Finset.Icc 1 j, ((m:ℝ)*(2/k))^(2*j-u)) <=
      ((L+1:ℕ):ℝ)*dC d^(2*L) := by
    calc
      _ <= ∑ _u ∈ Finset.Icc 1 j, dC d^(2*L) :=
        Finset.sum_le_sum fun u _ => Hn (by omega)
      _ <= _ := by
        simp only [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j <= L+1 by omega)) (by positivity)
  have hco : (j:ℝ)*(m:ℝ)^2*J + 2*(j:ℝ)^2*a*m + (2*(j:ℝ)^2+1)*z <=
      collision d L*(k:ℝ)^2*((J:ℝ)+1) := by
    calc
      _ <= (L:ℝ)*(d*(k:ℝ))^2*J + 2*(L:ℝ)^2*k*(d*(k:ℝ)) +
          (2*(L:ℝ)^2+1)*(4*(k:ℝ)^2) := by gcongr
      _ <= _ := by rw [← sub_nonneg]; unfold collision; ring_nf; positivity
  have hinv : 1 <= θ⁻¹ := (one_le_inv₀ Ht).mpr hT1
  have hci : (θ^(c+j))⁻¹^2*((J:ℝ)+1) <= k := by
    rw [← inv_pow, ← pow_mul]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hinv (by omega)) (by positivity)).trans hgate
  have HB : (j:ℝ)*z*m + (θ^(c+j))⁻¹^2 *
      ((j:ℝ)*(m:ℝ)^2*J + 2*(j:ℝ)^2*a*m + (2*(j:ℝ)^2+1)*z) <=
      (4*(L:ℝ)*d + collision d L)*(k:ℝ)^3 := by
    calc
      _ <= (L:ℝ)*(4*(k:ℝ)^2)*(d*(k:ℝ)) +
          (θ^(c+j))⁻¹^2*(collision d L*(k:ℝ)^2*((J:ℝ)+1)) := by gcongr
      _ = (L:ℝ)*(4*(k:ℝ)^2)*(d*(k:ℝ)) +
          collision d L*(k:ℝ)^2*((θ^(c+j))⁻¹^2*((J:ℝ)+1)) := by ring
      _ <= (L:ℝ)*(4*(k:ℝ)^2)*(d*(k:ℝ)) + collision d L*(k:ℝ)^2*k := by
        have hcc : 0 <= collision d L := by unfold collision; positivity
        gcongr
      _ = _ := by ring
  unfold Ob
  calc
    _ <= (aM L)^2 * (M L k:ℝ)^(2*L) * (2:ℝ)^L *
        (((L+1:ℕ):ℝ)*dC d^(2*L)) * ((4*(L:ℝ)*d + collision d L)*(k:ℝ)^3) := by
      have hnn : 0 <= ∑ u ∈ Finset.Icc 1 j, ((m:ℝ)*(2/k))^(2*j-u) := Finset.sum_nonneg fun _ _ => by positivity
      gcongr
      all_goals first | omega | norm_num
    _ = _ := by unfold oc; ring

end
end GC

end

