import Conjectures.Erdos.P124.Part45
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {f : Finset ℕ → ℝ} {I J : Finset ℕ} {A H K L G P W : ℕ}

noncomputable def emDebit (u v t : ℕ) (S V : Finset ℕ) :=
  ((range v).filter (fun i => u+2^i ≤ t ∧ ecRoom S t (2^i) ∧ ecAnn V t i)).card

structure ejBill (B : Finset ℕ) (u v w k P D : ℕ) (x : ℝ) : Prop where
  start : u ≤ w
  stop : w ≤ v
  slots : k ≤ (emSlots B u w x).card
  local_cost : (epfSupport B u w x).card ≤ P
  terminal : ecDepth v u - ecDepth v w ≤ D
  crossing : ∀ S ⊆ Ico u w, S.card ≤ k →
    ∑ t ∈ S, emDebit u v t S (epfSupport B u v x) ≤ P

lemma ejBill.tick (h : ejBill B u v w k P D x) (hi : i < k) :
    emTick B u v x i < w :=
  (emPad_lt _ (hi.trans_le (h.slots.trans (card_le_card (emSlots_mono le_rfl h.stop B x)))) _).mpr
    (by rw [emSlots_ord _ _ h.start h.stop];exact hi.trans_le h.slots)

lemma ejBill.mark (h : ejBill B u v w k P D (f S)) (hi : i < k) :
    emMark B u v f S i < w := (emMark_tick _ _ _ _ _ _).trans_lt (h.tick hi)

lemma emDepth_room (hs : j < v) (hd : ecDepth v (i+1) = ecDepth v j)
    (h : 4*n+1 ≤ Nat.log 2 (j-i)) : j+2^n ≤ v := by
  have hh : j-i ≠ 0 := by
    intro hh
    rw [hh,Nat.log_zero_right] at h
    omega
  have h₁ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 (v-(i+1))+1)
  have h₂ := Nat.pow_log_le_self 2 (show Nat.log 2 (v-j)+1 ≠ 0 by omega)
  unfold ecDepth at hd
  rw [hd,pow_succ'] at h₁
  have h₃ : Nat.log 2 (j-i) ≤ Nat.log 2 (v-(i+1)) := Nat.log_mono_right (by omega)
  have h₄ : n ≤ Nat.log 2 (v-j) := by omega
  have h₅ := (Nat.pow_le_pow_right (by decide : 0 < 2) h₄).trans
    (Nat.pow_log_le_self _ (by omega))
  omega

lemma emTrial_of_quiet (hr : ∀ b ∈ B, 2 ≤ b) (hd : emDistinct x y t C)
    (hx : ecQuiet (epfSupport B u v x) (t+w) (t+l))
    (hy : ecQuiet (epfSupport B u v y) (t+w) (t+l))
    (hu : u ≤ t) (hv : t+l ≤ v) : emTrial B t w l C := by
  refine ⟨x,y,⟨hd.1,hd.2.trans ?_⟩,?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (by omega)) (abs_nonneg _)
  ext ⟨b,i⟩
  simp only [epfTrace]
  split
  · rename_i h
    have hb := (mem_product.mp (mem_filter.mp h).1).1
    obtain ⟨_,h₁,h₂⟩ := (epfPlace_iff (hr _ hb)).mp h
    rw [hx.of_digit hb (by omega) hv i h₁ h₂,hy.of_digit hb (by omega) hv i h₁ h₂]
  rfl

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

def ejLater (u t : ℕ) (S : Finset ℕ) := if u<t then insert u S else ∅

noncomputable def ejLevels (G : ecParams) (B : Finset ℕ) (a b v N : ℕ) (x : ℝ) :=
  ∑ t ∈ epfSupport B a b x, ecLevel G (ejLater a t (epfSupport B a v x)) t N

noncomputable def ejPrivate (B : Finset ℕ) (a b v H : ℕ) (x : ℝ) :=
  ∑ t ∈ epfSupport B a b x, ecSecret B a v x t H

def ejCross (B : Finset ℕ) (a b v A P : ℕ) (x : ℝ) :=
  ∀ S ⊆ Ico a b, ∑ t ∈ S, emDebit a v t S (epfSupport B a v x) ≤ A*(P+S.card)

structure ejRun (X : Finset ℝ) (t : ℝ → ℕ) (u v W r : ℕ)
    (J : Finset ℕ) (a b : ℕ → ℕ) (f : Fin r → ℝ) (σ : ℕ → Fin r → ℤ) : Prop where
  rows : ∀ i, f i ∈ X
  steps : J.card ≤ r
  cuts : ∀ j ∈ J, u ≤ a j ∧ a j ≤ b j ∧ b j ≤ v
  order : ∀ i ∈ J, ∀ j ∈ J, i < j → b i ≤ a j
  signs : ∀ j ∈ J, ∀ i, |σ j i| ≤ 1
  active : ∀ j ∈ J, ∀ i, σ j i ≠ 0 → b j ≤ t (f i) + W
  live : ∀ j ∈ J, ∃ i, σ j i ≠ 0

def ejBooks (B : Finset ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ G : ecParams, ∃ d : ℕ, 1 ≤ d ∧
  ∀ r W : ℕ, 1 ≤ r → ∃ A : ℕ, 1 ≤ A ∧ ∀ H : ℕ, ∃ E : ℕ,
  ∀ u v g K L : ℕ, ∀ X : Finset ℝ, ∀ t : ℝ → ℕ, ∀ M : efsMeta,
    efsStage B u v g d K L X t M →
    ∀ J : Finset ℕ, ∀ a b : ℕ → ℕ, ∀ f : Fin r → ℝ, ∀ σ : ℕ → Fin r → ℤ,
      ejRun X t u v W r J a b f σ →
      (∀ j ∈ J, ejCross B (a j) (b j) v A (M.h+M.p+1) (emAngle (σ j) f)) ∧
      (∀ N : ℕ, ∑ j ∈ J, ejLevels G B (a j) (b j) v N (emAngle (σ j) f) ≤
        C*r*(M.h+M.p+M.b)+E) ∧
      (∑ j ∈ J, ejPrivate B (a j) (b j) v (Nat.log 2 (b j-u+1)+W) (emAngle (σ j) f) ≤
        A*(M.h+M.p+1)+E) ∧
      (∑ j ∈ J, ejPrivate B (a j) (b j) v H (emAngle (σ j) f) ≤ C*r*M.h+E)

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

structure ejOffer (X : Finset ℝ) (t : ℝ → ℕ) (u v W r : ℕ)
    (b : ℕ) (f : Fin r → ℝ) (σ : Fin r → ℤ) : Prop where
  rows : ∀ i, f i ∈ X
  end_cut : u ≤ b ∧ b ≤ v
  signs : ∀ i, |σ i| ≤ 1
  active : ∀ i, σ i ≠ 0 → b ≤ t (f i) + W
  least : ∃ i, σ i ≠ 0 ∧ t (f i) ≤ b

def ejReaches (B : Finset ℕ) : Prop :=
  ∀ C : ℕ, (∃ a b, ecLaw B a b C) →
  ∀ r W : ℕ, 1 ≤ r → ∃ K₀ R : ℕ, ∀ K ≥ K₀,
  ∀ u v g d L : ℕ, ∀ X : Finset ℝ, ∀ t : ℝ → ℕ, ∀ M : efsMeta,
    efsStage B u v g d K L X t M →
    ∀ a A : ℕ, u ≤ a → ∀ S : Finset ℕ, ∀ y : ℕ → ℝ, ∀ b : ℕ → ℕ,
    ecPool B a v A S y →
    (∀ i ∈ S, i < b i ∧ ∃ f σ, ejOffer X t u v W r (b i) f σ ∧ y i = emAngle σ f) →
    ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i < j → j+C ≤ l → ecDepth v i = ecDepth v j →
    3*(Nat.log 2 (j-i)/128) ≤ Nat.log 2 (b i-u+1)+R

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

def ejQuoted (B : Finset ℕ) (X : Finset ℝ) (t : ℝ → ℕ) (u v W r : ℕ)
    (price : ℕ → ℕ → ℝ → ℕ) : Prop :=
  ∀ a : ℕ, u ≤ a → ∀ A : ℕ, ∀ T : Finset (ℕ × ℝ),
    (∀ p ∈ T, a ≤ p.1 ∧ price a p.1 p.2 ≤ A ∧
      ∃ f σ, ejOffer X t u v W r p.1 f σ ∧ p.2 = emAngle σ f) →
    (∀ p ∈ T, ∀ q ∈ T, ecRoot B a p.2 = ecRoot B a q.2) →
    (T.image (fun p => epfTrace B a p.1 p.2)).card ≤ 2^A

def ejPrices (B : Finset ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 1 ≤ d ∧ ∃ C : ℝ, 1 ≤ C ∧
  ∀ r W : ℕ, 1 ≤ r → ∃ g : ℕ, 1 ≤ g ∧
  ∀ L K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧
  ∀ u v : ℕ, ∀ X : Finset ℝ, ∀ t : ℝ → ℕ, ∀ M : efsMeta,
    efsStage B u v g d K L X t M →
    ∃ price : ℕ → ℕ → ℝ → ℕ, ejQuoted B X t u v W r price ∧
      ∀ J : Finset ℕ, ∀ a b : ℕ → ℕ, ∀ f : Fin r → ℝ, ∀ σ : ℕ → Fin r → ℤ,
        ejRun X t u v W r J a b f σ →
        ∑ j ∈ J, (price (a j) (b j) (emAngle (σ j) f) : ℝ) ≤
          ε*r*(M.h+M.p+M.b:ℝ) + C*r*M.e + (K:ℝ)/8*(M.z+1:ℝ)

end

section EAAlone
open Finset
open scoped Classical

lemma ea_silent {B : Finset ℕ} {b s W : ℕ} {x : ℝ} (hb : 2 ≤ b) (hB : b ∈ B)
    (hx : ∀ t ∈ Ico s (s+W), ¬epfFires B x t) :
    ∃ z : ℤ, (2:ℝ)^W * |epfQ b s * x - z| ≤ b := by
  have he (n) (hn : s ≤ epfTime b n) (hn' : epfTime b n < s+W) :
      epfDigit b n x = epfDigit b n 0 := by
    have hh : epfDigit b n x = 0 := by
      by_contra hy
      exact hx _ (mem_Ico.mpr ⟨hn,hn'⟩) ⟨b,hB,n,rfl,hy⟩
    norm_num [hh,show epfDigit b n 0 = 0 by norm_num [epfDigit,epfRound]]
  obtain ⟨z,hz⟩ := epfDigit_approx hb (Nat.le_add_right _ _) he
  rw [sub_zero,pow_add,mul_assoc] at hz
  exact ⟨z,(lt_of_mul_lt_mul_left (by rw [mul_comm _ (b:ℝ)];exact hz.trans_lt (epfQ_lt_real hb s))
    (by positivity : 0 ≤ (2:ℝ)^s)).le⟩

lemma ea_compare {r : ℕ} (f : Fin r → ℝ) (σ : Fin r → ℤ) (i : Fin r)
    (hs : ∀ j, |σ j| ≤ 1) (hi : σ i ≠ 0)
    {w q b : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ b)
    (h : ∀ j, σ j ≠ 0 → j ≠ i → ∃ z : ℤ, w*|q*f j-z| ≤ b)
    (hy : ∃ z : ℤ, w*|q*emAngle σ f-z| ≤ b) :
    ∃ z : ℤ, w*|q*f i-z| ≤ (r+1)*b := by
  let S := (univ : Finset (Fin r)).erase i
  have h₀ (j) (hj : j∈S) :
      ∃ z : ℤ, w*|q*((σ j:ℝ)*f j)-z| ≤ b := by
    by_cases hz : σ j = 0
    · exact ⟨0,by simpa [hz] using hb⟩
    obtain ⟨m,hm⟩ := h j hz (mem_erase.mp hj).1
    refine ⟨σ j*m,?_⟩
    rw [Int.cast_mul,show q*((σ j:ℝ)*f j)-σ j*m = σ j*(q*f j-m) by ring,abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
      (by exact_mod_cast hs j)) hw).trans hm
  choose! z hz using h₀
  let k := ∑ j∈S,z j
  obtain ⟨m,hm⟩ := hy
  have ha : w*|q * (∑ j∈S,(σ j:ℝ)*f j) - k| ≤ r*b := by
    rw [show (k:ℝ)=∑ j∈S,(z j:ℝ) by simp [k],mul_sum,←sum_sub_distrib]
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hw).trans
    rw [mul_sum]
    apply (sum_le_sum hz).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show S.card ≤ r by simp [S])) hb
  have hc : (σ i:ℝ) = 1 ∨ (σ i:ℝ) = -1 := by
    have hz : σ i = 1 ∨ σ i = -1 := by have := abs_le.mp (hs i);omega
    rcases hz with hh|hh <;> simp [hh]
  refine ⟨σ i*(m-k),?_⟩
  have he : emAngle σ f = (∑ j∈S,(σ j:ℝ)*f j)+(σ i:ℝ)*f i :=
    (sum_erase_add _ _ (mem_univ i)).symm
  have hh : |q*f i-((σ i*(m-k):ℤ):ℝ)| =
      |(q*emAngle σ f-m) - (q*(∑ j∈S,(σ j:ℝ)*f j)-k)| := by
    rw [he,Int.cast_mul,Int.cast_sub]
    rcases hc with hh|hh
    · rw [hh];congr 1;ring
    rw [hh,←abs_neg (q*f i-_)]
    congr 1
    ring
  rw [hh]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) hw).trans
  rw [mul_add]
  linarith only [hm,ha]

lemma ea_alone {B : Finset ℕ} (hb : ∀ b ∈ B, 2 ≤ b) (r : ℕ) :
    ∃ W : ℕ, 1 ≤ W ∧ ∀ (f : Fin r → ℝ) (σ : Fin r → ℤ) (i : Fin r) (s : ℕ),
      (∀ j, |σ j| ≤ 1) → σ i ≠ 0 → epfFires B (f i) s →
      (∀ j, σ j ≠ 0 → j ≠ i → ∀ t ∈ Ico s (s+W), ¬ epfFires B (f j) t) →
      ∃ t ∈ Ico s (s+W), epfFires B (emAngle σ f) t := by
  let D := B.sup id
  let W := 2*D*(r+1)*D+1
  refine ⟨W,Nat.succ_pos _,?_⟩
  intro f σ i s hs hi hx hq
  obtain ⟨b,hb',n,ht,hn⟩ := hx
  by_contra! h
  obtain ⟨z,hz⟩ := ea_compare f σ i hs hi
    (by positivity : 0 ≤ (2:ℝ)^W) (Nat.cast_nonneg (α:=ℝ) b)
    (fun j hj hj' => ea_silent (hb _ hb') hb' (hq j hj hj'))
    (ea_silent (hb _ hb') hb' h)
  have he := emStep_fires (hb _ hb') ht hn (fun _ _ => z)
  unfold emErr at he
  have hh : (2:ℝ)^W ≤ 2*b*(r+1)*b := by
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)^W),
      mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (2:ℝ)*b)]
  have hh' : 2^W ≤ 2*b*(r+1)*b := by exact_mod_cast hh
  have hD : b ≤ D := le_sup (f:=id) hb'
  have hc : 2*b*(r+1)*b ≤ 2*D*(r+1)*D := by gcongr
  exact Nat.lt_two_pow_self.not_ge (hh'.trans (hc.trans (Nat.le_succ _)))

end EAAlone

section EPAggIndex
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}

noncomputable def euaIndex {α : Type} (S : Finset α) (x : α) : ℕ :=
  if h : x ∈ S then (S.equivFin ⟨x,h⟩).val else 0

lemma euaIndex_lt {α : Type} {S : Finset α} {x : α} (h : x ∈ S) :
    euaIndex S x < S.card := by
  rw [euaIndex,dite_eq_left h]
  exact Fin.isLt _

lemma euaIndex_eq {α : Type} {S : Finset α} {x y : α} (hx : x ∈ S) (hy : y ∈ S)
    (h : euaIndex S x = euaIndex S y) : x = y := by
  rw [euaIndex,dite_eq_left hx,euaIndex,dite_eq_left hy] at h
  exact congrArg Subtype.val (S.equivFin.injective (Fin.ext h))

noncomputable def euaOffers (X : Finset ℝ) (u v r : ℕ) : Finset (ℕ × ℝ) :=
  Icc u v ×ˢ ((efBox (fun _ : Fin r => Icc (-1:ℤ) 1) ×ˢ
    efBox (fun _ : Fin r => X)).image (fun z => emAngle z.1 z.2))

lemma euaOffers_mem {f : Fin r → ℝ} {σ : Fin r → ℤ} (h : ejOffer X t u v W r b f σ) :
    (b,emAngle σ f) ∈ euaOffers X u v r :=
  mem_product.mpr ⟨mem_Icc.mpr h.end_cut, mem_image.mpr ⟨(σ,f),mem_product.mpr
    ⟨efBox.mem.mpr (fun i => mem_Icc.mpr (abs_le.mp (h.signs i))),
       efBox.mem.mpr h.rows⟩,rfl⟩⟩

noncomputable def euaTraces (B : Finset ℕ) (X : Finset ℝ) (t : ℝ → ℕ) (u v W r : ℕ)
    (p : ℕ → ℕ → ℝ → ℕ) (a : ℕ) (ρ : B → ℤ) (A : ℕ) :=
  ((euaOffers X u v r).filter (fun z => ecRoot B a z.2 = ρ ∧ a ≤ z.1 ∧ p a z.1 z.2 ≤ A ∧
    ∃ f σ, ejOffer X t u v W r z.1 f σ ∧ z.2 = emAngle σ f)).image
      (fun z => epfTrace B a z.1 z.2)

lemma euaTraces_card (h : ejQuoted B X t u v W r p) (ha : u ≤ a) (ρ : B → ℤ) (A : ℕ) :
    (euaTraces B X t u v W r p a ρ A).card ≤ 2^A :=
  h a ha A _ (fun _ hz => (mem_filter.mp hz).2.2)
    (fun _ hz _ hw => (mem_filter.mp hz).2.1.trans (mem_filter.mp hw).2.1.symm)

lemma euaTraces_mem {f : Fin r → ℝ} {σ : Fin r → ℤ} (B : Finset ℕ) (p : ℕ → ℕ → ℝ → ℕ)
    (h : ejOffer X t u v W r b f σ) (ha : a ≤ b) :
    epfTrace B a b (emAngle σ f) ∈ euaTraces B X t u v W r p a (ecRoot B a (emAngle σ f))
      (p a b (emAngle σ f)) :=
  mem_image.mpr ⟨_,mem_filter.mpr ⟨euaOffers_mem h,rfl,ha,le_rfl,_,_,h,rfl⟩,rfl⟩

end EPAggIndex

section EPAggCarry
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}
variable {f f' : Fin r → ℝ} {σ σ' : Fin r → ℤ}

noncomputable def euaRoot (B : Finset ℕ) (u : ℕ) (σ : Fin r → ℤ) (f : Fin r → ℝ) :
    B → ℤ := fun b => emRoots σ f b (epfQIdx b u)

lemma euaRoot_sign (B : Finset ℕ) (u n : ℕ) (f : Fin (n+n) → ℝ) :
    euaRoot B u (efaSign n) f = efaSum B n u f := by
  funext b
  simp only [euaRoot,emRoots,efaSum,efaOld,epfQ_real,emNear]

noncomputable def euaBox (B : Finset ℕ) (d : ℕ) : Finset (B → ℤ) :=
  efBox (fun _ : B => Icc (-(d:ℤ)) d)

noncomputable def euaCarry (B : Finset ℕ) (u : ℕ) (σ : Fin r → ℤ) (f : Fin r → ℝ) :
    B → ℤ := euaRoot B u σ f - ecRoot B u (emAngle σ f)

lemma euaCarry_mem (B : Finset ℕ) (u : ℕ) (hs : ∀ i, |σ i| ≤ 1) (f : Fin r → ℝ) :
    euaCarry B u σ f ∈ euaBox B (r+1) := by
  apply efBox.mem.mpr
  intro b
  apply mem_Icc.mpr
  rw [←abs_le]
  have h := emRoots_error hs f b u
  rw [emErr,Fintype.card_fin,abs_le] at h
  have hh := epfRound_err ((epfQ b u:ℝ)*emAngle σ f)
  rw [abs_le] at hh
  have he : |(euaCarry B u σ f b:ℝ)| ≤ (r:ℝ)+1 := by
    rw [euaCarry,Pi.sub_apply,Int.cast_sub,euaRoot,ecRoot,abs_le]
    constructor <;> linarith only [h,hh]
  exact_mod_cast he

lemma euaRoot_eq (h : euaCarry B a σ f = euaCarry B a σ' f') :
    euaRoot B a σ f = euaRoot B a σ' f' ↔
      ecRoot B a (emAngle σ f) = ecRoot B a (emAngle σ' f') := by
  unfold euaCarry at h
  constructor
  · intro he
    rw [he] at h
    exact sub_right_inj.mp h
  intro he
  rw [he] at h
  exact sub_left_inj.mp h

lemma euaRoot_end (hr : ∀ b ∈ B, 2 ≤ b) (ha : a ≤ b) (h : ecRoot B a x = ecRoot B a y)
    (ht : epfTrace B a b x = epfTrace B a b y) : ecRoot B b x = ecRoot B b y := by
  ext i
  have h₀ := congrFun h i
  have hb := hr _ i.property
  have he := epfDigit_transport (epfQIdx_mono i.val ha) (fun j hj hj' =>
    epfTrace_digit hb i.property ht j ((epfQIdx_le_time hb).mp hj)
      ((epfTime_lt_QIdx hb).mp hj'))
  simp only [ecRoot,epfQ_real] at h₀ ⊢
  rw [h₀,sub_self,mul_zero] at he
  exact sub_eq_zero.mp he

end EPAggCarry

section EPAggTicket
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}
variable {f f' : Fin r → ℝ} {σ σ' : Fin r → ℤ}

abbrev euaInk (B : Finset ℕ) := (ℕ × ℕ) × (B → ℤ) × (B → ℤ)

noncomputable def euaTicket (B : Finset ℕ) (X : Finset ℝ) (t : ℝ → ℕ) (u v W : ℕ)
    (p : ℕ → ℕ → ℝ → ℕ) (a b : ℕ) (σ : Fin r → ℤ) (f : Fin r → ℝ) : euaInk B :=
  let x := emAngle σ f
  ((p a b x, euaIndex (euaTraces B X t u v W r p a (ecRoot B a x) (p a b x))
      (epfTrace B a b x)), euaCarry B a σ f, euaCarry B b σ f)

noncomputable def euaBoxes (B : Finset ℕ) (r : ℕ) :=
  euaBox B (r+1) ×ˢ euaBox B (r+1)

lemma euaTicket_bounds (hp : ejQuoted B X t u v W r p) (h : ejOffer X t u v W r b f σ)
    (hu : u ≤ a) (ha : a ≤ b) :
    let T := euaTicket B X t u v W p a b σ f
    T.1.2 < 2^T.1.1 ∧ T.2 ∈ euaBoxes B r := by
  refine ⟨?_,mem_product.mpr ⟨euaCarry_mem _ _ h.signs _,euaCarry_mem _ _ h.signs _⟩⟩
  exact (euaIndex_lt (euaTraces_mem B p h ha)).trans_le (euaTraces_card hp hu _ _)

lemma euaTicket_trace {b' : ℕ} (h : ejOffer X t u v W r b f σ)
    (h' : ejOffer X t u v W r b' f' σ') (ha : a ≤ b) (ha' : a ≤ b')
    (h₀ : euaRoot B a σ f = euaRoot B a σ' f')
    (ht : euaTicket B X t u v W p a b σ f = euaTicket B X t u v W p a b' σ' f') :
    epfTrace B a b (emAngle σ f) = epfTrace B a b' (emAngle σ' f') := by
  simp only [euaTicket,Prod.mk.injEq] at ht
  have he := (euaRoot_eq ht.2.1).mp h₀
  have hm := euaTraces_mem B p h ha
  have hj := ht.1.2
  rw [he,ht.1.1] at hm hj
  exact euaIndex_eq hm (euaTraces_mem _ p h' ha') hj

lemma euaTicket_exit (hr : ∀ b ∈ B, 2 ≤ b) (h : ejOffer X t u v W r b f σ)
    (h' : ejOffer X t u v W r b f' σ') (ha : a ≤ b)
    (h₀ : euaRoot B a σ f = euaRoot B a σ' f')
    (ht : euaTicket B X t u v W p a b σ f = euaTicket B X t u v W p a b σ' f') :
    euaRoot B b σ f = euaRoot B b σ' f' := by
  have hh := euaTicket_trace h h' ha ha h₀ ht
  simp only [euaTicket,Prod.mk.injEq] at ht
  exact (euaRoot_eq ht.2.2).mpr (euaRoot_end hr ha ((euaRoot_eq ht.2.1).mp h₀) hh)

end EPAggTicket

section EPAggGas
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}

noncomputable def euaFee (m : ℕ) (ε : ℝ) := (m:ℝ)*(((m:ℝ)+1)/ε+1)

lemma euaFee_nn (m : ℕ) (he : 0 < ε) : 0 ≤ euaFee m ε := by
  unfold euaFee
  positivity

lemma eua_gas (m : ℕ) (he : 0 < ε) (hr : 0 ≤ R) :
    (R+1)^m ≤ Real.exp (ε*R + euaFee m ε) := by
  let A := ((m:ℝ)+1)/ε
  let D := ε*R/((m:ℝ)+1)
  have ha : 0 ≤ A := by unfold A; positivity
  have hd : 0 ≤ D := by unfold D; positivity
  have had : A*D = R := by unfold A D; field_simp
  have ht : R+1 ≤ Real.exp (D + (A+1)) := by
    rw [Real.exp_add]
    apply le_trans (b:=(D+1)*(A+1))
    · nlinarith
    exact mul_le_mul (Real.add_one_le_exp _) (by linarith only [Real.add_one_le_exp (A+1)])
      (by positivity) (Real.exp_pos _).le
  apply (pow_le_pow_left₀ (by positivity) ht m).trans
  rw [←Real.exp_nat_mul,Real.exp_le_exp,euaFee,mul_add]
  apply add_le_add_left
  apply le_trans (b:=((m:ℝ)+1)*D)
  · gcongr; linarith
  unfold D
  apply le_of_eq
  field_simp

lemma eua_binary (m : ℕ) : (2:ℝ)^m ≤ Real.exp (m:ℝ) := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  simpa only [←Real.exp_nat_mul,mul_one] using (pow_le_pow_left₀ (by positivity) h m)

noncomputable def euaBudgets (m : ℕ) (R : ℝ) :=
  (efBox (fun _ : Fin m => range (⌊R⌋₊+1))).filter
    (fun P => (∑ i, (P i:ℝ)) ≤ R)

noncomputable def euaCodes (m : ℕ) (R : ℝ) :=
  (euaBudgets m R).biUnion (fun P => {P} ×ˢ efBox (fun i => range (2 ^ P i)))

lemma euaCodes_mem {P I : Fin m → ℕ} (h : ∀ i, I i < 2 ^ P i)
    (hr : (∑ i, (P i:ℝ)) ≤ R) : (P,I) ∈ euaCodes m R := by
  refine mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨efBox.mem.mpr ?_,hr⟩,
    mem_product.mpr ⟨mem_singleton_self _,efBox.mem.mpr (fun i => mem_range.mpr (h i))⟩⟩
  intro i
  apply mem_range.mpr
  exact Nat.lt_succ_iff.mpr (Nat.le_floor ((single_le_sum
    (f:=fun i => (P i : ℝ)) (fun _ _ => by positivity) (mem_univ i)).trans hr))

lemma euaCodes_card (m : ℕ) (hr : 0 ≤ R) :
    ((euaCodes m R).card:ℝ) ≤ Real.exp (2*R + euaFee m 1) := by
  have h : ((euaBudgets m R).card:ℝ) ≤ Real.exp (R+euaFee m 1) := by
    apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
    rw [efBox.const,Fintype.card_fin,card_range,Nat.cast_add,Nat.cast_one]
    apply le_trans (b:=(R+1)^m)
    · gcongr
      exact Nat.floor_le hr
    simpa only [one_mul] using eua_gas m (show (0:ℝ) < 1 by norm_num) hr
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply le_trans (b:=∑ _ ∈ euaBudgets m R, Real.exp R)
  · apply sum_le_sum
    intro P hP
    simp only [card_product,card_singleton,one_mul,efBox,Fintype.card_piFinset,card_range,
      prod_pow_eq_pow_sum,Nat.cast_pow,Nat.cast_ofNat]
    apply (eua_binary _).trans
    rw [Real.exp_le_exp,Nat.cast_sum]
    exact (mem_filter.mp hP).2
  rw [sum_const,nsmul_eq_mul,show 2*R + euaFee m 1 = R+euaFee m 1 + R by ring,
    Real.exp_add (R+_) R]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

end EPAggGas

section EPAggSpace
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}

noncomputable def euaInks (B : Finset ℕ) (r m : ℕ) (R : ℝ) :=
  (euaCodes m R ×ˢ efBox (fun _ : Fin m => euaBoxes B r)).image
    (fun z i => ((z.1.1 i,z.1.2 i),z.2 i))

lemma euaInks_mem {T : Fin m → euaInk B}
    (ht : ∀ i, (T i).1.2 < 2^(T i).1.1 ∧ (T i).2 ∈ euaBoxes B r)
    (hr : (∑ i, ((T i).1.1:ℝ)) ≤ R) : T ∈ euaInks B r m R :=
  mem_image.mpr ⟨((fun i => (T i).1.1,fun i => (T i).1.2),fun i => (T i).2),
    mem_product.mpr ⟨euaCodes_mem (fun i => (ht i).1) hr,efBox.mem.mpr (fun i => (ht i).2)⟩,
    rfl⟩

noncomputable def euaInkFee (B : Finset ℕ) (r m : ℕ) : ℝ :=
  euaFee m 1 + m*(euaBoxes B r).card

lemma euaInkFee_nn (B : Finset ℕ) (r m : ℕ) : 0 ≤ euaInkFee B r m := by
  unfold euaInkFee euaFee
  positivity

lemma eua_count_exp (b : ℕ) : (b:ℝ) ≤ Real.exp (b:ℝ) :=
  le_trans (by linarith) (Real.add_one_le_exp _)

lemma euaInks_card (B : Finset ℕ) (r m : ℕ) (hr : 0 ≤ R) :
    ((euaInks B r m R).card:ℝ) ≤ Real.exp (2*R + euaInkFee B r m) := by
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [card_product,Nat.cast_mul,efBox.const,Fintype.card_fin,euaInkFee,←add_assoc,
    Real.exp_add,Real.exp_nat_mul]
  exact mul_le_mul (euaCodes_card m hr)
    (pow_le_pow_left₀ (by positivity) (eua_count_exp _) m) (by positivity) (Real.exp_pos _).le

lemma eua_product {α β : Type} {S : Finset α} {T : Finset β} {A F : ℝ}
    (hS : (S.card:ℝ) ≤ Real.exp A) (hT : (T.card:ℝ) ≤ Real.exp F) :
    ((S ×ˢ T).card : ℝ) ≤ Real.exp (A+F) := by
  rw [card_product,Nat.cast_mul,Real.exp_add]
  exact mul_le_mul hS hT (by positivity) (Real.exp_pos _).le

lemma eua_image {α β γ : Type} [DecidableEq γ] {S : Finset α} (T : Finset β) (F : α → β) (G : α → γ)
    (h : ∀ x ∈ S, F x ∈ T)
    (he : ∀ x ∈ S, ∀ y ∈ S, F x = F y → G x = G y) :
    ((S.image G).card:ℝ) ≤ T.card := by
  have hh (z : γ) (hz : z ∈ S.image G) : ∃ x ∈ S, G x = z := mem_image.mp hz
  classical
  by_cases hn : S.Nonempty
  · have : Nonempty α := ⟨hn.choose⟩
    choose! f hf hf' using hh
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun z => F (f z)) (fun z hz => h _ (hf z hz))
    intro z hz w hw hzw
    exact (hf' z hz).symm.trans ((he _ (hf z hz) _ (hf w hw) hzw).trans (hf' w hw))
  simp [not_nonempty_iff_eq_empty.mp hn]

end EPAggSpace

section EPAggDense
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}
variable {f f' : Fin r → ℝ} {σ σ' : Fin r → ℤ}

noncomputable def euaDense (B : Finset ℕ) (u l : ℕ) (σ : Fin r → ℤ) (f : Fin r → ℝ) :
    Fin l → B → ℤ := fun i b => emStep (emRoots σ f) b (u+i.val)

noncomputable def euaDenseSpace (B : Finset ℕ) (r l : ℕ) :=
  efBox (fun _ : Fin l => euaBox B (r*emD B))

lemma euaDense_mem (hr : ∀ b ∈ B, 2 ≤ b) (hs : ∀ i, |σ i| ≤ 1) (f : Fin r → ℝ)
    (u l : ℕ) : euaDense B u l σ f ∈ euaDenseSpace B r l := by
  apply efBox.mem.mpr
  intro i
  apply efBox.mem.mpr
  intro b
  apply mem_Icc.mpr
  rw [←abs_le,euaDense,emRoots_step]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _ : Fin r, (emD B:ℤ))
  · apply sum_le_sum
    intro w _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hs w)).trans
      ((emStep_bound (hr _ b.property) _ _).trans (by exact_mod_cast emD_le b.property))
  simp

lemma euaDense_exit (h : euaRoot B u σ f = euaRoot B u σ' f')
    (hd : euaDense B u l σ f = euaDense B u l σ' f') :
    euaRoot B (u+l) σ f = euaRoot B (u+l) σ' f' := by
  suffices hh : ∀ j ≤ l, euaRoot B (u+j) σ f = euaRoot B (u+j) σ' f' from hh l le_rfl
  intro j hj
  induction j with
  | zero => simpa
  | succ j ih =>
    ext b
    have hh := congrFun (ih (by omega)) b
    have he := congrFun (congrFun hd ⟨j,hj⟩) b
    change emStep (emRoots σ f) b (u+j) = emStep (emRoots σ' f') b (u+j) at he
    unfold euaRoot at hh ⊢
    rw [emStep,emStep,hh] at he
    exact sub_left_inj.mp he

noncomputable def euaGrowth (B : Finset ℕ) : ℝ := B.card*(4*(emD B:ℝ)+1)

lemma euaGrowth_nn (B : Finset ℕ) : 0 ≤ euaGrowth B := by unfold euaGrowth; positivity

lemma euaDenseSpace_card (B : Finset ℕ) (l q : ℕ) :
    ((euaDenseSpace B (2^q+2^q) l).card:ℝ) ≤ Real.exp (euaGrowth B*(q+1)*l) := by
  have hh : ((Icc (-(((2^q+2^q)*emD B:ℕ):ℤ)) (((2^q+2^q)*emD B:ℕ):ℤ)).card:ℝ) ≤
      Real.exp ((4*(emD B:ℝ)+1)*(q+1)) := by
    have hi (n : ℕ) : (Icc (-(n:ℤ)) n).card = 2*n+1 := by rw [Int.card_Icc]; omega
    rw [hi]
    push_cast
    apply le_trans (b:=(4*(emD B:ℝ)+1)*2^q)
    · linarith only [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=q)]
    apply (mul_le_mul (le_trans (by linarith) (Real.add_one_le_exp (4*(emD B:ℝ)+1)))
      (eua_binary q) (by positivity) (Real.exp_pos _).le).trans
    rw [←Real.exp_add,Real.exp_le_exp]
    nlinarith [Nat.cast_nonneg (α:=ℝ) q, Nat.cast_nonneg (α:=ℝ) (emD B)]
  rw [euaDenseSpace,efBox.const,Fintype.card_fin,euaBox,efBox.const,Fintype.card_coe,euaGrowth,
    mul_comm _ (l:ℝ),Real.exp_nat_mul,mul_assoc (B.card:ℝ),Real.exp_nat_mul]
  gcongr

end EPAggDense

section EPAggSingle
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}

structure euaBound (B : Finset ℕ) (X : Finset ℝ) (t : ℝ → ℕ) (u v W r : ℕ)
    (p : ℕ → ℕ → ℝ → ℕ) (R : ℝ) : Prop where
  nn : 0 ≤ R
  quoted : ejQuoted B X t u v W r p
  cost : ∀ J : Finset ℕ, ∀ a b : ℕ → ℕ, ∀ f : Fin r → ℝ, ∀ σ : ℕ → Fin r → ℤ,
    ejRun X t u v W r J a b f σ →
      ∑ j ∈ J, (p (a j) (b j) (emAngle (σ j) f) : ℝ) ≤ R

lemma eua_sign (n : ℕ) (i : Fin (n+n)) : |efaSign n i| = 1 := by
  unfold efaSign
  split <;> simp

lemma eua_sign_ne (n : ℕ) (i : Fin (n+n)) : efaSign n i ≠ 0 := by
  rw [←abs_ne_zero,eua_sign]
  exact one_ne_zero

lemma eua_offer_single (h : efsStage B u v g d K L X t M)
    (hn : 0 < n) (W : ℕ) {f : Fin (n+n) → ℝ}
    (hf : f ∈ efaZero B n u (X.filter (fun x => t x = j))) :
    ejOffer X t u v W (n+n) j f (efaSign n) := by
  have hh (i : Fin (n+n)) := mem_filter.mp (efBox.mem.mp (mem_filter.mp hf).1 i)
  let i : Fin (n+n) := ⟨0,by omega⟩
  have hv := h.bounds _ (hh i).1
  have hi := (hh i).2
  exact ⟨fun i => (hh i).1,by omega,fun i => (eua_sign _ i).le,
    fun k _ => (hh k).2.symm.le.trans (Nat.le_add_right _ _),i,eua_sign_ne n i,hi.le⟩

lemma euaBound.single {f : Fin r → ℝ} {σ : Fin r → ℤ}
    (hp : euaBound B X t u v W r p R) (h : ejOffer X t u v W r b f σ) :
    (fun _ : Fin 1 => euaTicket B X t u v W p u b σ f) ∈ euaInks B r 1 R := by
  apply euaInks_mem (fun _ => euaTicket_bounds hp.quoted h le_rfl h.end_cut.1)
  obtain ⟨i,hi,-⟩ := h.least
  have hh : ejRun X t u v W r {0} (fun _ => u) (fun _ => b) f (fun _ => σ) := by
    refine ⟨h.rows,?_,fun _ _ => ⟨le_rfl,h.end_cut⟩,?_,fun _ _ => h.signs,
      fun _ _ => h.active,fun _ _ => ⟨i,hi⟩⟩
    · simp only [card_singleton]
      exact Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt i.isLt)
    simp
  simpa [euaTicket] using hp.cost _ _ _ _ _ hh

end EPAggSingle

section EPAggAppend
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}

lemma eua_zero {f : Fin (n+n) → ℝ} (hf : f ∈ efaZero B n u X) :
    efaSum B n u f = 0 := (mem_filter.mp hf).2

lemma eua_append_count (hn : 0 < n) (hr : ∀ b ∈ B, 2 ≤ b) (h : efsStage B u v g d K L X t M)
    (hp : euaBound B X t u v W (n+n) p R) (j : ℕ) :
    (((efaZero B n u (X.filter (fun x => t x = j))).image (efaSum B n (j+M.l))).card:ℝ) ≤
      (euaInks B (n+n) 1 R ×ˢ euaDenseSpace B (n+n) M.l).card := by
  let V := efaZero B n u (X.filter (fun x => t x = j))
  let T (f : Fin (n+n) → ℝ) := euaTicket B X t u v W p u j (efaSign n) f
  let F (f : Fin (n+n) → ℝ) := (fun _ : Fin 1 => T f,euaDense B j M.l (efaSign n) f)
  have he (f : Fin (n+n) → ℝ) (hf : f ∈ V) := eua_offer_single h (n:=n)
    hn W hf
  apply eua_image (S:=V) _ F
  · intro f hf
    exact mem_product.mpr ⟨hp.single (he f hf),euaDense_mem hr (he f hf).signs _ _ _⟩
  intro f hf f' hf' hff
  unfold F at hff
  obtain ⟨h₃,h₄⟩ := Prod.mk.inj hff
  have ht : T f = T f' := congrFun h₃ 0
  have h₀ : euaRoot B u (efaSign n) f = euaRoot B u (efaSign n) f' := by
    rw [euaRoot_sign,euaRoot_sign,eua_zero hf,eua_zero hf']
  have h₁ := euaTicket_exit hr (he f hf) (he f' hf') (he f hf).end_cut.1 h₀ ht
  have h₂ := euaDense_exit h₁ h₄
  rw [euaRoot_sign,euaRoot_sign] at h₂
  exact h₂

lemma eua_append (hr : ∀ b ∈ B, 2 ≤ b) (h : efsStage B u v g d K L X t M)
    (hp : euaBound B X t u v W (2^q+2^q) p R) (j : ℕ)
    (hh : 2*R + euaInkFee B (2^q+2^q) 1 + euaGrowth B*(q+1)*M.l ≤ C) :
    efaAppend B (2^q) u (j+M.l) (X.filter (fun x => t x = j)) C :=
  (eua_append_count (by positivity : 0 < 2^q) hr h hp j).trans
    ((eua_product (euaInks_card B (2^q+2^q) 1 hp.nn) (euaDenseSpace_card B M.l q)).trans
      (Real.exp_le_exp.mpr hh))

end EPAggAppend

section EPAggSwap
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}

lemma eua_swap {P : Equiv.Perm (Fin r)} {i z : Fin r}
    (hi : 2*j ≤ (P i).val) (hz : 2*j ≤ (P z).val) (he : z ≠ i) (hj : 2*j+1 < r) :
    ∃ Q : Equiv.Perm (Fin r), (Q i).val = 2*j+1 ∧ (Q z).val = 2*j ∧
      (∀ w, (P w).val < 2*j → Q w = P w) ∧
      (∀ w, 2*j ≤ (P w).val → 2*j ≤ (Q w).val) := by
  let a : Fin r := ⟨2*j+1,hj⟩
  let b : Fin r := ⟨2*j,by omega⟩
  let R := P.trans (Equiv.swap (P i) a)
  have hai : R i = a := Equiv.swap_apply_left _ _
  have hR (w : Fin r) (hw : (P w).val < 2*j) : R w = P w := by
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by intro he'; have := congrArg Fin.val he'; simp [a] at this;omega)
  have hr : 2*j ≤ (R z).val := by
    by_cases h : P z = a
    · simp [R,h,hi]
    rw [show R z = P z from Equiv.swap_apply_of_ne_of_ne
      (P.injective.ne he) h]
    exact hz
  let Q := R.trans (Equiv.swap (R z) b)
  have hQ (w : Fin r) (hw : (P w).val < 2*j) : Q w = P w := by
    change Equiv.swap (R z) b (R w) = _
    rw [hR w hw,Equiv.swap_apply_of_ne_of_ne (by omega) (by intro he'; have := congrArg Fin.val he'; simp [b] at this;omega)]
  refine ⟨Q,?_,?_,hQ,?_⟩
  · have hh : Q i = R i := Equiv.swap_apply_of_ne_of_ne
      (R.injective.ne (Ne.symm he)) (by rw [hai];simp [a,b])
    rw [hh,hai]
  · change (Equiv.swap (R z) b (R z)).val = _
    rw [Equiv.swap_apply_left]
  intro w hw
  by_contra! h
  let y := P.symm (Q w)
  have hy : P y = Q w := P.apply_symm_apply _
  have h' := (hQ y (by rwa [hy])).trans hy
  have he' := Q.injective h'
  rw [he'] at hy
  omega

end EPAggSwap

section EPAggOrder
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}
variable {P : Equiv.Perm (Fin r)} {f f' : Fin r → ℝ} {S S' : ℕ → ℕ}

def euaNear (B : Finset ℕ) (u W : ℕ) (t : ℝ → ℕ) (s : ℕ) (x : ℝ) : Prop :=
  ∃ k ∈ insert (t x) (epfSupport B u (t x) x), s ≤ k ∧ k ≤ s+W

lemma euaNear_silent (hu : u ≤ s) (ht : s ≤ t x) (h : ¬euaNear B u W t s x) :
    ∀ k ∈ Ico s (s+W), ¬epfFires B x k := by
  intro k hk he
  obtain ⟨hl,hr⟩ := mem_Ico.mp hk
  by_cases hx : k < t x
  · exact h ⟨k,mem_insert_of_mem (mem_filter.mpr ⟨mem_Ico.mpr ⟨hu.trans hl,hx⟩,he⟩),hl,hr.le⟩
  exact h ⟨t x,mem_insert_self _ _,ht,by omega⟩

def euaOrder (B : Finset ℕ) (u W m : ℕ) (t : ℝ → ℕ) (f : Fin r → ℝ)
    (P : Equiv.Perm (Fin r)) : Prop :=
  ∀ j < m, ∃ i z : Fin r, (P i).val = 2*j+1 ∧ (P z).val = 2*j ∧
    (∀ k, 2*j ≤ (P k).val → t (f i) ≤ t (f k)) ∧
    ((∃ k, 2*j ≤ (P k).val ∧ k ≠ i ∧ euaNear B u W t (t (f i)) (f k)) →
      euaNear B u W t (t (f i)) (f z))

lemma eua_pick (B : Finset ℕ) (u W : ℕ) (t : ℝ → ℕ) (f : Fin r → ℝ)
    (P : Equiv.Perm (Fin r)) (hj : 2*j+1 < r) :
    ∃ i z, 2*j ≤ (P i).val ∧ 2*j ≤ (P z).val ∧ z ≠ i ∧
      (∀ k, 2*j ≤ (P k).val → t (f i) ≤ t (f k)) ∧
      ((∃ k, 2*j ≤ (P k).val ∧ k ≠ i ∧ euaNear B u W t (t (f i)) (f k)) →
        euaNear B u W t (t (f i)) (f z)) := by
  let T := univ.filter (fun i => 2*j ≤ (P i).val)
  let a := P.symm ⟨2*j,by omega⟩
  let b := P.symm ⟨2*j+1,hj⟩
  have ha : (P a).val = 2*j := by simp [a]
  have hb : (P b).val = 2*j+1 := by simp [b]
  have h : T.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,ha.ge⟩⟩
  obtain ⟨i,hi,hh⟩ := exists_min_image T (fun i => t (f i)) h
  have hm (k : Fin r) (hk : 2*j ≤ (P k).val) := hh k (mem_filter.mpr ⟨mem_univ _,hk⟩)
  by_cases he : ∃ k, 2*j ≤ (P k).val ∧ k ≠ i ∧ euaNear B u W t (t (f i)) (f k)
  · obtain ⟨z,hz,hz',hn⟩ := he
    exact ⟨i,z,(mem_filter.mp hi).2,hz,hz',hm,fun _ => hn⟩
  have hz : ∃ z, 2*j ≤ (P z).val ∧ z ≠ i := by
    by_cases hai : a = i
    · exact ⟨b,by omega,by intro hbi; rw [hbi] at hb; rw [hai] at ha;omega⟩
    exact ⟨a,ha.ge,hai⟩
  obtain ⟨z,hz,hz'⟩ := hz
  exact ⟨i,z,(mem_filter.mp hi).2,hz,hz',hm,fun h => (he h).elim⟩

end EPAggOrder

section EPAggPerm
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}
variable {P : Equiv.Perm (Fin r)} {f f' : Fin r → ℝ} {S S' : ℕ → ℕ}

lemma eua_order (B : Finset ℕ) (u W : ℕ) (t : ℝ → ℕ) (f : Fin r → ℝ)
    (hm : 2*m ≤ r) : ∃ P, euaOrder B u W m t f P := by
  induction m with
  | zero => exact ⟨Equiv.refl _,fun _ hj => by omega⟩
  | succ m ih =>
    obtain ⟨P,hP⟩ := ih (by omega)
    have h : 2*m+1 < r := by omega
    obtain ⟨i,z,hi,hz,he,hmin,hn⟩ := eua_pick B u W t f P h
    obtain ⟨Q,h₁,h₂,h₃,h₄⟩ := eua_swap hi hz he h
    have hu (k : Fin r) (j : ℕ) (hj : j ≤ m) : 2*j ≤ (Q k).val ↔ 2*j ≤ (P k).val := by
      by_cases hk : (P k).val < 2*m
      · rw [h₃ k hk]
      have := h₄ k (by omega)
      omega
    refine ⟨Q,fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hl
    · refine ⟨i,z,h₁,h₂,fun k h => hmin k ((hu k _ le_rfl).mp h),?_⟩
      rintro ⟨k,hk,hk',hn'⟩
      exact hn ⟨k,(hu k _ le_rfl).mp hk,hk',hn'⟩
    obtain ⟨i',z',hi',hz',hmin',hn'⟩ := hP j hl
    refine ⟨i',z',by rw [h₃ i' (by omega),hi'],by rw [h₃ z' (by omega),hz'],
      fun k h => hmin' k ((hu k _ hl.le).mp h),?_⟩
    rintro ⟨k,hk,hk',hn''⟩
    exact hn' ⟨k,(hu k _ hl.le).mp hk,hk',hn''⟩

noncomputable def euaRow (P : Equiv.Perm (Fin r)) (f : Fin r → ℝ) (i : ℕ) :=
  if hi : i < r then f (P.symm ⟨i,hi⟩) else 0

lemma euaRow_at {i : Fin r} (h : (P i).val = j) (f : Fin r → ℝ) :
    euaRow P f j = f i := by
  subst j
  simp [euaRow]

noncomputable def euaStart (t : ℝ → ℕ) (P : Equiv.Perm (Fin r)) (f : Fin r → ℝ) (j : ℕ) :=
  t (euaRow P f (2*j+1))

lemma euaStart_eq {i : Fin r} (h : (P i).val = 2*j+1) (t : ℝ → ℕ) (f : Fin r → ℝ) :
    euaStart t P f j = t (f i) := by rw [euaStart,euaRow_at h]

end EPAggPerm

section EPAggCut
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}
variable {P : Equiv.Perm (Fin (n+n))} {f f' : Fin (n+n) → ℝ}

def euaLive (P : Equiv.Perm (Fin (n+n))) (j : ℕ) (i : Fin (n+n)) :=
  if 2*j ≤ (P i).val then efaSign n i else 0

lemma euaLive_bound (P : Equiv.Perm (Fin (n+n))) (j : ℕ) (i : Fin (n+n)) :
    |euaLive P j i| ≤ 1 := by unfold euaLive;split <;> simp [eua_sign]

lemma euaLive_ne {i : Fin (n+n)} : euaLive P j i ≠ 0 ↔ 2*j ≤ (P i).val := by
  unfold euaLive
  split <;> simp_all [eua_sign_ne]

lemma euaLive_first (P : Equiv.Perm (Fin (n+n))) : euaLive P 0 = efaSign n := by
  funext i
  simp [euaLive]

noncomputable def euaOut (v W : ℕ) (t : ℝ → ℕ) (P : Equiv.Perm (Fin r))
    (f : Fin r → ℝ) (j : ℕ) := min v (euaStart t P f j + W)

noncomputable def euaIn (u v W : ℕ) (t : ℝ → ℕ) (P : Equiv.Perm (Fin r)) (f : Fin r → ℝ) :
    ℕ → ℕ
  | 0 => u
  | j+1 => euaOut v W t P f j

structure euaPlan (B : Finset ℕ) (u v W m : ℕ) (X : Finset ℝ) (t : ℝ → ℕ)
    (P : Equiv.Perm (Fin (n+n))) (f : Fin (n+n) → ℝ) : Prop where
  rows : ∀ i, f i ∈ X
  bounds : ∀ i, u ≤ t (f i) ∧ t (f i) ≤ v
  order : euaOrder B u W m t f P

lemma euaPlan.offer (h : euaPlan B u v W m X t P f) (hj : j < m) :
    ejOffer X t u v W (n+n) (euaOut v W t P f j) f (euaLive P j) := by
  obtain ⟨i,z,hi,hz,hl,-⟩ := h.order j hj
  rw [euaOut,euaStart_eq hi]
  have hv := h.bounds i
  refine ⟨h.rows,by omega,euaLive_bound _ _,?_,i,euaLive_ne.mpr (by omega),by omega⟩
  intro k hk
  have := hl k (euaLive_ne.mp hk)
  omega

lemma euaPlan.active (h : euaPlan B u v W m X t P f) (hi : i ≤ j) (hj : j < m) :
    euaOut v W t P f i ≤ euaStart t P f j + W := by
  obtain ⟨k,z,hk,-⟩ := h.order j hj
  rw [euaStart_eq hk]
  exact (h.offer (hi.trans_lt hj)).active k (euaLive_ne.mpr (by omega))

lemma euaPlan.mono (h : euaPlan B u v W m X t P f) (hi : i ≤ j) (hj : j < m) :
    euaOut v W t P f i ≤ euaOut v W t P f j :=
  le_min (h.offer (hi.trans_lt hj)).end_cut.2 (h.active hi hj)

lemma euaPlan.input (h : euaPlan B u v W m X t P f) (hj : j < m) :
    u ≤ euaIn u v W t P f j ∧ euaIn u v W t P f j ≤ euaOut v W t P f j := by
  cases j with
  | zero => exact ⟨le_rfl,(h.offer hj).end_cut.1⟩
  | succ j => exact ⟨(h.offer (by omega : j < m)).end_cut.1,h.mono (Nat.le_succ _) hj⟩

end EPAggCut

section EPAggRun
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}
variable {P : Equiv.Perm (Fin (n+n))} {f f' : Fin (n+n) → ℝ}

lemma euaPlan.run (h : euaPlan B u v W m X t P f) (hm : m ≤ n+n) :
    ejRun X t u v W (n+n) (range m) (euaIn u v W t P f) (euaOut v W t P f) f (euaLive P) := by
  refine ⟨h.rows,by simpa,?_,?_,fun j _ => euaLive_bound P j,
    fun j hj => (h.offer (mem_range.mp hj)).active,?_⟩
  · intro j hj
    have hl := mem_range.mp hj
    exact ⟨(h.input hl).1,(h.input hl).2,(h.offer hl).end_cut.2⟩
  · intro i _ j hj hij
    cases j with
    | zero => omega
    | succ j => exact h.mono (Nat.le_of_lt_succ hij) (Nat.lt_of_succ_lt (mem_range.mp hj))
  intro j hj
  obtain ⟨i,hi,-⟩ := (h.offer (mem_range.mp hj)).least
  exact ⟨i,hi⟩

noncomputable def euaMarks (B : Finset ℕ) (u v W : ℕ) (X : Finset ℝ) (t : ℝ → ℕ)
    (p : ℕ → ℕ → ℝ → ℕ) (P : Equiv.Perm (Fin (n+n))) (f : Fin (n+n) → ℝ)
    (j : ℕ) : euaInk B :=
  euaTicket B X t u v W p (euaIn u v W t P f j) (euaOut v W t P f j) (euaLive P j) f

lemma euaBound.marks (hp : euaBound B X t u v W (n+n) p R)
    (h : euaPlan B u v W m X t P f) (hm : m ≤ n+n) :
    (fun j : Fin m => euaMarks B u v W X t p P f j) ∈ euaInks B (n+n) m R := by
  apply euaInks_mem
  · intro j
    exact euaTicket_bounds hp.quoted (h.offer j.isLt) (h.input j.isLt).1 (h.input j.isLt).2
  rw [Fin.sum_univ_eq_sum_range (fun j => ((euaMarks B u v W X t p P f j).1.1:ℝ)) m]
  exact hp.cost _ _ _ _ _ (h.run hm)

end EPAggRun

section EPAggLast
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}
variable {P : Equiv.Perm (Fin (n+n))} {f f' : Fin (n+n) → ℝ}

noncomputable def euaLast (B : Finset ℕ) (v : ℕ) (T : ℕ × ℕ → ℤ) :=
  ((range v).filter (fun k => ∃ c ∈ B, ∃ l : ℕ, epfTime c l = k ∧ T (c,l) ≠ 0)).sup id

lemma euaLast_le (hr : ∀ b ∈ B, 2 ≤ b) (v a b : ℕ) (x : ℝ) :
    euaLast B v (epfTrace B a b x) ≤ b := by
  apply Finset.sup_le
  intro k hk
  obtain ⟨c,hc,l,hl,he⟩ := (mem_filter.mp hk).2
  have hh : (c,l) ∈ epfPlaces B a b := by
    by_contra h
    exact he (ite_eq_right h)
  obtain ⟨-,-,ht⟩ := (epfPlace_iff (hr c hc)).mp hh
  exact hl ▸ ht.le

lemma euaLast_ge (hr : ∀ b ∈ B, 2 ≤ b) (hv : b ≤ v) (ha : a ≤ k) (hb : k < b)
    (hf : epfFires B x k) : k ≤ euaLast B v (epfTrace B a b x) := by
  obtain ⟨c,hc,l,hl,he⟩ := hf
  have hh : (c,l) ∈ epfPlaces B a b := (epfPlace_iff (hr c hc)).mpr
    ⟨hc,by omega,by omega⟩
  apply le_sup (f:=id)
  exact mem_filter.mpr ⟨mem_range.mpr (hb.trans_le hv),c,hc,l,hl,
    by simpa only [epfTrace,hh,ite_true] using he⟩

noncomputable def euaList (B : Finset ℕ) (u v a : ℕ) (t : ℝ → ℕ) (x : ℝ) (T : ℕ × ℕ → ℤ) :=
  insert a (insert v (insert (euaLast B v T) (insert (t x) (epfSupport B u (t x) x))))

lemma euaList_card {T : ℕ × ℕ → ℤ} (h : efsStage B u v g d K L X t M)
    (hx : x ∈ X) (a : ℕ) : (euaList B u v a t x T).card ≤ M.h+4 := by
  unfold euaList
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  exact (card_insert_le _ _).trans (Nat.succ_le_succ (h.hidden x hx))

noncomputable def euaHints (B : Finset ℕ) (u v W : ℕ) (t : ℝ → ℕ)
    (P : Equiv.Perm (Fin (n+n))) (f : Fin (n+n) → ℝ) (j : ℕ) :=
  let a := euaIn u v W t P f j
  let b := euaOut v W t P f j
  euaList B u v a t (euaRow P f (2*j)) (epfTrace B a b (emAngle (euaLive P j) f))

lemma euaPlan.hints (h : euaPlan B u v W m X t P f) (hj : j < m)
    (hs : efsStage B u v g d K L X t M) :
    (euaHints B u v W t P f j).card ≤ M.h + 4 := by
  obtain ⟨i,z,hi,hz,-⟩ := h.order j hj
  apply euaList_card hs
  rw [euaRow_at hz]
  exact h.rows z

end EPAggLast

section EPAggHint
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}
variable {P : Equiv.Perm (Fin (n+n))} {f f' : Fin (n+n) → ℝ}

def euaAlone (B : Finset ℕ) (r W : ℕ) : Prop :=
  ∀ (f : Fin r → ℝ) (σ : Fin r → ℤ) (i : Fin r) (s : ℕ),
      (∀ j, |σ j| ≤ 1) → σ i ≠ 0 → epfFires B (f i) s →
      (∀ j, σ j ≠ 0 → j ≠ i → ∀ t ∈ Ico s (s+W), ¬ epfFires B (f j) t) →
      ∃ t ∈ Ico s (s+W), epfFires B (emAngle σ f) t

def euaHit (S : Finset ℕ) (s W : ℕ) := ∃ k ∈ S, s ≤ k ∧ k ≤ s+W

lemma euaPlan.hit (h : euaPlan B u v W m X t P f) (hj : j < m)
    (hs : efsStage B u v g d K L X t M) (hr : ∀ b ∈ B, 2 ≤ b) (hw : euaAlone B (n+n) W) :
    euaHit (euaHints B u v W t P f j) (euaStart t P f j) W := by
  obtain ⟨i,z,hi,hz,hl,hn⟩ := h.order j hj
  let a := euaIn u v W t P f j
  let b := euaOut v W t P f j
  let y := emAngle (euaLive P j) f
  have he : b = min v (t (f i)+W) := by unfold b; rw [euaOut,euaStart_eq hi]
  have ha : a ≤ b := (h.input hj).2
  have hv := h.bounds i
  change euaHit (euaList B u v a t (euaRow P f (2*j)) (epfTrace B a b y)) _ _
  rw [euaStart_eq hi,euaRow_at hz]
  unfold euaList
  by_cases hat : t (f i) ≤ a
  · exact ⟨a,mem_insert_self _ _,hat,by omega⟩
  by_cases hvt : v ≤ t (f i)+W
  · exact ⟨v,mem_insert_of_mem (mem_insert_self _ _),hv.2,hvt⟩
  by_cases hz' : euaNear B u W t (t (f i)) (f z)
  · obtain ⟨k,hk,hk'⟩ := hz'
    exact ⟨k,mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hk)),hk'⟩
  have hf := hs.fires _ (h.rows i) (by omega)
  obtain ⟨k,hk,hk'⟩ := hw f (euaLive P j) i _ (euaLive_bound _ _) (euaLive_ne.mpr
    (by omega)) hf (fun w h₁ h₂ =>
      euaNear_silent hv.1 (hl w (euaLive_ne.mp h₁)) (fun he' =>
        hz' (hn ⟨w,euaLive_ne.mp h₁,h₂,he'⟩)))
  obtain ⟨hk₁,hk₂⟩ := mem_Ico.mp hk
  refine ⟨euaLast B v (epfTrace B a b y),
    mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)),?_,?_⟩
  · exact hk₁.trans (euaLast_ge hr (by omega) (by omega) (by omega) hk')
  exact (euaLast_le hr _ _ _ _).trans (by omega)

end EPAggHint

section EPAggSlot
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}
variable {P : Equiv.Perm (Fin (n+n))} {f f' : Fin (n+n) → ℝ}

noncomputable def euaSlot (S : Finset ℕ) (s W : ℕ) : ℕ × ℕ :=
  if h : euaHit S s W then (euaIndex S h.choose,h.choose-s) else (0,0)

lemma euaSlot_lt {S : Finset ℕ} (h : euaHit S s W) :
    (euaSlot S s W).1 < S.card ∧ (euaSlot S s W).2 ≤ W := by
  rw [euaSlot,dite_eq_left h]
  obtain ⟨hm,hs,hh⟩ := h.choose_spec
  exact ⟨euaIndex_lt hm,by dsimp;omega⟩

lemma euaSlot_eq {S : Finset ℕ} {s' : ℕ} (h : euaHit S s W) (h' : euaHit S s' W)
    (he : euaSlot S s W = euaSlot S s' W) : s = s' := by
  rw [euaSlot,dite_eq_left h,euaSlot,dite_eq_left h',Prod.mk.injEq] at he
  obtain ⟨hm,hs,hh⟩ := h.choose_spec
  obtain ⟨hm',hs',hh'⟩ := h'.choose_spec
  have hh'' := euaIndex_eq hm hm' he.1
  omega

noncomputable def euaSpots (B : Finset ℕ) (u v W : ℕ) (t : ℝ → ℕ)
    (P : Equiv.Perm (Fin (n+n))) (f : Fin (n+n) → ℝ) (j : ℕ) :=
  euaSlot (euaHints B u v W t P f j) (euaStart t P f j) W

noncomputable def euaSlots (W m h : ℕ) :=
  efBox (fun _ : Fin m => range (h+4) ×ˢ range (W+1))

lemma euaPlan.spots (h : euaPlan B u v W m X t P f) (hs : efsStage B u v g d K L X t M)
    (hr : ∀ b ∈ B, 2 ≤ b) (hw : euaAlone B (n+n) W) :
    (fun j : Fin m => euaSpots B u v W t P f j) ∈ euaSlots W m M.h := by
  apply efBox.mem.mpr
  intro j
  obtain ⟨h₁,h₂⟩ := euaSlot_lt (h.hit j.isLt hs hr hw)
  exact mem_product.mpr ⟨mem_range.mpr (h₁.trans_le (h.hints j.isLt hs)),
    mem_range.mpr (Nat.lt_succ_iff.mpr h₂)⟩

noncomputable def euaSpotFee (W m : ℕ) (ε : ℝ) :=
  euaFee m ε + (m:ℝ)*(4*(W+1))

lemma euaSpotFee_nn (W m : ℕ) (he : 0 < ε) : 0 ≤ euaSpotFee W m ε := by
  unfold euaSpotFee euaFee
  positivity

lemma euaSlots_card (W m k : ℕ) (he : 0 < ε) :
    ((euaSlots W m k).card:ℝ) ≤ Real.exp (ε*k+euaSpotFee W m ε) := by
  rw [euaSlots,efBox.const,Fintype.card_fin,card_product,card_range,card_range,Nat.cast_mul,
    Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,euaSpotFee,←add_assoc,
    Real.exp_add,Real.exp_nat_mul]
  apply le_trans (b:=((k:ℝ)+1)^m*(4*((W:ℝ)+1))^m)
  · rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) W]
  exact mul_le_mul (eua_gas m he (by positivity)) (pow_le_pow_left₀ (by positivity)
    (le_trans (by linarith) (Real.add_one_le_exp _)) m) (by positivity) (Real.exp_pos _).le

end EPAggSlot

section EPAggMatch
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}
variable {P : Equiv.Perm (Fin (n+n))} {f f' : Fin (n+n) → ℝ}

def euaAgree (P : Equiv.Perm (Fin r)) (f f' : Fin r → ℝ) (k : ℕ) :=
  ∀ i, (P i).val < k → f i = f' i

lemma euaAgree.row (h : euaAgree P f f' (2*j+1)) :
    euaRow P f (2*j) = euaRow P f' (2*j) := by
  unfold euaRow
  split
  · exact h _ (by simp)
  rfl

lemma euaAgree.shift (h : euaAgree P f f' (2*(j+1)+1))
    (he : euaRoot B a (euaLive P j) f = euaRoot B a (euaLive P j) f') :
    euaRoot B a (euaLive P (j+1)) f = euaRoot B a (euaLive P (j+1)) f' := by
  funext b
  rw [←sub_eq_zero,←sub_eq_zero.mpr (congrFun he b)]
  simp only [euaRoot,emRoots,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : (P i).val < 2*(j+1)+1
  · rw [h i hi,sub_self,sub_self]
  simp [euaLive,show 2*(j+1) ≤ (P i).val by omega,show 2*j ≤ (P i).val by omega]

lemma eua_match (hr : ∀ b ∈ B, 2 ≤ b) (hw : euaAlone B (n+n) W)
    (hs : efsStage B u v g d K L X t M)
    (h : euaPlan B u v W m X t P f) (h' : euaPlan B u v W m X t P f') (hj : j < m)
    (hc : euaMarks B u v W X t p P f j = euaMarks B u v W X t p P f' j)
    (hz : euaSpots B u v W t P f j = euaSpots B u v W t P f' j)
    (hf : euaAgree P f f' (2*j+1))
    (ha : euaIn u v W t P f j = euaIn u v W t P f' j)
    (h₀ : euaRoot B (euaIn u v W t P f j) (euaLive P j) f =
      euaRoot B (euaIn u v W t P f j) (euaLive P j) f') :
    euaStart t P f j = euaStart t P f' j ∧
    euaRoot B (euaOut v W t P f j) (euaLive P j) f =
      euaRoot B (euaOut v W t P f j) (euaLive P j) f' := by
  have ha' := (h'.input hj).2
  rw [←ha] at ha'
  unfold euaMarks at hc
  rw [←ha] at hc
  have ht := euaTicket_trace (h.offer hj) (h'.offer hj) (h.input hj).2 ha' h₀ hc
  have hh : euaHints B u v W t P f j = euaHints B u v W t P f' j := by
    simp only [euaHints,←ha,hf.row,ht]
  have h₁ := h.hit hj hs hr hw
  unfold euaSpots at hz
  rw [hh] at h₁ hz
  have he := euaSlot_eq h₁ (h'.hit hj hs hr hw) hz
  have hb : euaOut v W t P f j = euaOut v W t P f' j := by rw [euaOut,euaOut,he]
  have hv := h'.offer hj
  rw [←hb] at hc hv
  exact ⟨he,euaTicket_exit hr (h.offer hj) hv (h.input hj).2 h₀ hc⟩

end EPAggMatch

section EPAggTwin
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}
variable {P : Equiv.Perm (Fin (n+n))} {f f' : Fin (n+n) → ℝ}

lemma eua_twin (hr : ∀ b ∈ B, 2 ≤ b) (hw : euaAlone B (n+n) W)
    (hs : efsStage B u v g d K L X t M)
    (h : euaPlan B u v W m X t P f) (h' : euaPlan B u v W m X t P f')
    (hz : f ∈ efaZero B n u X) (hz' : f' ∈ efaZero B n u X)
    (hc : ∀ j < m, euaMarks B u v W X t p P f j = euaMarks B u v W X t p P f' j)
    (hw' : ∀ j < m, euaSpots B u v W t P f j = euaSpots B u v W t P f' j)
    (hj : j < m) (hf : euaAgree P f f' (2*j+1)) :
    euaStart t P f j = euaStart t P f' j ∧
    euaRoot B (euaOut v W t P f j) (euaLive P j) f =
      euaRoot B (euaOut v W t P f j) (euaLive P j) f' := by
  induction j with
  | zero =>
    apply eua_match hr hw hs h h' hj (hc _ hj) (hw' _ hj) hf rfl
    rw [euaIn,euaLive_first,euaRoot_sign,euaRoot_sign,eua_zero hz,eua_zero hz']
  | succ j ih =>
    obtain ⟨he,h₀⟩ := ih (by omega) (fun i hi => hf i (by omega))
    apply eua_match hr hw hs h h' hj (hc _ hj) (hw' _ hj) hf
    · rw [euaIn,euaIn,euaOut,euaOut,he]
    rw [euaIn]
    exact hf.shift h₀

def euaOdd (hm : 2*m ≤ n) (j : Fin m) : Fin n := ⟨2*j.val+1,by omega⟩

lemma euaOdd_card (hm : 2*m ≤ n) : (univ.image (euaOdd hm)).card = m := by
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  intro i j h
  have hh : 2*i.val+1 = 2*j.val+1 := congrArg Fin.val h
  omega

lemma euaAgree.of_first (hm : 2*m ≤ n) (j : Fin m)
    (h : ∀ i : Fin n, i < euaOdd hm j →
      f (P.symm (Fin.castAdd n i)) = f' (P.symm (Fin.castAdd n i))) :
    euaAgree P f f' (2*j.val+1) := by
  intro i hi
  let k : Fin n := ⟨(P i).val,by omega⟩
  have hk : Fin.castAdd n k = P i := Fin.ext rfl
  have he := h k hi
  rwa [hk,P.symm_apply_apply] at he

lemma euaOdd_read (hm : 2*m ≤ n) (j : Fin m) (t : ℝ → ℕ) (P : Equiv.Perm (Fin (n+n)))
    (f : Fin (n+n) → ℝ) :
    t (f (P.symm (Fin.castAdd n (euaOdd hm j)))) = euaStart t P f j := by
  rw [euaStart_eq (i:=P.symm (Fin.castAdd n (euaOdd hm j)))
    (by rw [P.apply_symm_apply];rfl)]

end EPAggTwin

section EPAggCell
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}
variable {P : Equiv.Perm (Fin (n+n))} {f f' : Fin (n+n) → ℝ}

abbrev euaLabel (B : Finset ℕ) (n m : ℕ) :=
  Equiv.Perm (Fin (n+n)) × (Fin m → euaInk B) × (Fin m → ℕ × ℕ)

noncomputable def euaView (B : Finset ℕ) (u v W m : ℕ) (X : Finset ℝ) (t : ℝ → ℕ)
    (p : ℕ → ℕ → ℝ → ℕ) (P : Equiv.Perm (Fin (n+n))) (f : Fin (n+n) → ℝ) :=
  ((fun j : Fin m => euaMarks B u v W X t p P f j),fun j : Fin m => euaSpots B u v W t P f j)

noncomputable def euaCell (B : Finset ℕ) (u v W : ℕ) (X : Finset ℝ) (t : ℝ → ℕ)
    (p : ℕ → ℕ → ℝ → ℕ) (Z : euaLabel B n m) :=
  (efaZero B n u X).filter (fun f => euaPlan B u v W m X t Z.1 f ∧
    euaView B u v W m X t p Z.1 f = Z.2)

lemma euaCell_record (hr : ∀ b ∈ B, 2 ≤ b) (hw : euaAlone B (n+n) W)
    (hs : efsStage B u v g d K L X t M) (hm : 2*m = n) (p : ℕ → ℕ → ℝ → ℕ)
    (Z : euaLabel B n m) : efaRecord n t (euaCell B u v W X t p Z) := by
  refine ⟨Z.1.symm,univ.image (euaOdd hm.le),by rw [euaOdd_card,hm],?_⟩
  intro i hi f hf f' hf' hff
  obtain ⟨j,-,rfl⟩ := mem_image.mp hi
  have ha := euaAgree.of_first hm.le j hff
  obtain ⟨hz,h,hc⟩ := mem_filter.mp hf
  obtain ⟨hz',h',hc'⟩ := mem_filter.mp hf'
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (hc.trans hc'.symm)
  rw [euaOdd_read hm.le j t Z.1 f,euaOdd_read hm.le j t Z.1 f']
  exact (eua_twin (p:=p) hr hw hs h h' hz hz' (fun k hk => congrFun h₁ ⟨k,hk⟩)
    (fun k hk => congrFun h₂ ⟨k,hk⟩) j.isLt ha).1

noncomputable def euaLabels (B : Finset ℕ) (n m W h : ℕ) (R : ℝ) : Finset (euaLabel B n m) :=
  univ ×ˢ euaInks B (n+n) m R ×ˢ euaSlots W m h

lemma euaLabels_mem (hr : ∀ b ∈ B, 2 ≤ b) (hw : euaAlone B (n+n) W)
    (hs : efsStage B u v g d K L X t M) (hm : 2*m = n)
    (hp : euaBound B X t u v W (n+n) p R) (hf : f ∈ efaZero B n u X) :
    ∃ Z ∈ euaLabels B n m W M.h R, f ∈ euaCell B u v W X t p Z := by
  obtain ⟨P,hP⟩ := eua_order B u W t f (by omega : 2*m ≤ n+n)
  have he := efBox.mem.mp (mem_filter.mp hf).1
  have h : euaPlan B u v W m X t P f := by
    refine ⟨he,?_,hP⟩
    intro i
    have := hs.bounds _ (he i)
    omega
  exact ⟨(P,euaView B u v W m X t p P f),mem_product.mpr ⟨mem_univ _,
    mem_product.mpr ⟨hp.marks h (by omega),h.spots hs hr hw⟩⟩,mem_filter.mpr ⟨hf,h,rfl⟩⟩

end EPAggCell

section EPAggCover
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}

noncomputable def euaCoverFee (B : Finset ℕ) (n m W : ℕ) (ε : ℝ) :=
  ((univ : Finset (Equiv.Perm (Fin (n+n)))).card:ℝ) +
    euaInkFee B (n+n) m + euaSpotFee W m ε

lemma euaCoverFee_nn (B : Finset ℕ) (n m W : ℕ) (he : 0 < ε) : 0 ≤ euaCoverFee B n m W ε :=
  (add_nonneg) (add_nonneg (Nat.cast_nonneg _) (euaInkFee_nn _ _ _)) (euaSpotFee_nn _ _ he)

lemma euaLabels_card (B : Finset ℕ) (n m W k : ℕ) (he : 0 < ε) (hr : 0 ≤ R) :
    ((euaLabels B n m W k R).card:ℝ) ≤
      Real.exp (2*R + ε*k + euaCoverFee B n m W ε) := by
  unfold euaLabels
  apply le_trans (eua_product (eua_count_exp _)
    (eua_product (euaInks_card B (n+n) m hr) (euaSlots_card W m k he)))
  unfold euaCoverFee
  apply le_of_eq
  congr 1
  ring

lemma eua_cover (hr : ∀ b ∈ B, 2 ≤ b) (hw : euaAlone B (n+n) W)
    (hs : efsStage B u v g d K L X t M) (hm : 2*m = n)
    (hp : euaBound B X t u v W (n+n) p R) (he : 0 < ε)
    (hh : 2*R + ε*M.h + euaCoverFee B n m W ε ≤ C) :
    efaCover B n u X t C := by
  let S := euaLabels B n m W M.h R
  let F : euaLabel B n m → Finset (Fin (n+n) → ℝ) := euaCell B u v W X t p
  refine ⟨S.image F,?_,?_,?_⟩
  · exact (Nat.cast_le.mpr card_image_le).trans
      ((euaLabels_card B n m W M.h he hp.nn).trans (Real.exp_le_exp.mpr hh))
  · intro V hV
    obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hV
    exact euaCell_record hr hw hs hm p Z
  intro f hf
  obtain ⟨Z,hZ,hz⟩ := euaLabels_mem hr hw hs hm hp hf
  exact mem_biUnion.mpr ⟨_,mem_image_of_mem F hZ,hz⟩

end EPAggCover

section EPAggBudget
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}

noncomputable def euaPrice (δ D : ℝ) (r K : ℕ) (M : efsMeta) : ℝ :=
  δ*r*(M.h+M.p+M.b:ℝ) + D*r*M.e + (K:ℝ)/8*(M.z+1:ℝ)

noncomputable def euaTotal (ε C : ℝ) (q K : ℕ) (M : efsMeta) : ℝ :=
  ε*2^q*(M.h+M.p+M.b:ℝ) + C*2^q*M.e + C*(q+1)*M.l + K*(M.z+1:ℝ)

lemma eua_budget {D Z E : ℝ} (he : 0 < ε) (hd : 4*D ≤ C) (hg : E ≤ C)
    (hq : 1 ≤ (2:ℝ)^q) (hk : 2*Z ≤ K) (M : efsMeta) :
    2*euaPrice (ε/8) D (2^q+2^q) K M + ε/8*M.h + E*(q+1)*M.l + Z ≤
      euaTotal ε C q K M := by
  let A := (M.h+M.p+M.b:ℝ)
  have ha : (M.h:ℝ) ≤ A := by
    unfold A
    linarith [Nat.cast_nonneg (α:=ℝ) M.p, Nat.cast_nonneg (α:=ℝ) M.b]
  have hb : (M.h:ℝ) ≤ 2^q*A := ha.trans (le_mul_of_one_le_left
    ((Nat.cast_nonneg _).trans ha) hq)
  have h₁ := mul_le_mul_of_nonneg_left hb he.le
  have h₂ := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (2:ℝ)^q*M.e)
  have h₃ := mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ ((q:ℝ)+1)*M.l)
  have h₄ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) M.z)
  have h₅ := mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) M.h)
  unfold euaPrice euaTotal
  unfold A at h₁
  push_cast
  linarith only [h₁,h₂,h₃,h₄,h₅,hk,Nat.cast_nonneg (α:=ℝ) K]

lemma eua_budget_pair {D : ℝ} (he : 0 < ε) (hd : 4*D ≤ C) (hg : euaGrowth B ≤ C)
    (hk : 2*(euaCoverFee B (2^q) m W (ε/8) + euaInkFee B (2^q+2^q) 1) ≤ K) (M : efsMeta) :
    let R := euaPrice (ε/8) D (2^q+2^q) K M
    let H := euaTotal ε C q K M
    2*R + ε/8*M.h + euaCoverFee B (2^q) m W (ε/8) ≤ H ∧
      2*R + euaInkFee B (2^q+2^q) 1 + euaGrowth B*(q+1)*M.l ≤ H := by
  have hh := eua_budget (q:=q) he hd hg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hk M
  have h₁ := euaCoverFee_nn B (2^q) m W (by positivity : 0 < ε/8)
  have h₂ := euaInkFee_nn B (2^q+2^q) 1
  have h₃ : 0 ≤ ε/8*M.h := by positivity
  have h₄ : 0 ≤ euaGrowth B*(q+1)*M.l :=
    mul_nonneg (mul_nonneg (euaGrowth_nn _) (by positivity)) (by positivity)
  dsimp only
  constructor <;> linarith only [hh,h₁,h₂,h₃,h₄]

end EPAggBudget

section EPAggStage
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {u v a b d i j k l m n q r s W L K g : ℕ} {X Y : Finset ℝ}
    {t : ℝ → ℕ} {M : efsMeta} {x y C R ε : ℝ} {p : ℕ → ℕ → ℝ → ℕ}

theorem eua_stages (hr : ∀ b ∈ B, 2 ≤ b) (hp : ejPrices B) : efsStages B := by
  intro ε he
  have he' : 0 < ε/8 := by positivity
  obtain ⟨d,hd,D,hD,hp'⟩ := hp (ε/8) he'
  let C := max (4*D) (euaGrowth B)
  have hc : 4*D ≤ C := le_max_left _ _
  have hb : euaGrowth B ≤ C := le_max_right _ _
  refine ⟨d,hd,C,by linarith,?_⟩
  intro q hq
  let m := 2^(q-1)
  have hm : 2*m = 2^q := by
    unfold m
    rw [←pow_succ',Nat.sub_add_cancel hq]
  obtain ⟨W,-,hw⟩ := ea_alone hr (2^q+2^q)
  obtain ⟨g,hg,hg'⟩ := hp' (2^q+2^q) W (by exact Nat.succ_le_of_lt (by positivity))
  refine ⟨g,hg,?_⟩
  intro L K₀
  let Z := 2*(euaCoverFee B (2^q) m W (ε/8) + euaInkFee B (2^q+2^q) 1)
  obtain ⟨K,hK,hK'⟩ := hg' L (max K₀ ⌈Z⌉₊)
  have hz : Z ≤ K := (Nat.le_ceil Z).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hK))
  refine ⟨K,(le_max_left _ _).trans hK,?_⟩
  intro u v X t M hs
  obtain ⟨p,hp₁,hp₂⟩ := hK' u v X t M hs
  have h : euaBound B X t u v W (2^q+2^q) p (euaPrice (ε/8) D (2^q+2^q) K M) :=
    ⟨by unfold euaPrice; positivity,hp₁,hp₂⟩
  obtain ⟨h₁,h₂⟩ := eua_budget_pair (q:=q) (m:=m) (W:=W) he hc hb hz M
  exact ⟨euaTotal ε C q K M,le_rfl,eua_cover hr hw hs hm h he' h₁,
    fun j _ => eua_append hr hs h j h₂⟩

end EPAggStage

section EPAggClose
open Finset Filter
open scoped Pointwise

theorem ep_suffices_prices
    (hc : ∀ {B : Finset ℕ} {p : ℕ → ℕ → ℝ}, epfModel B p → ejPrices B)
    (k : ℕ) (D : Finset ℕ) (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hg : D.gcd id = 1) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k :=
  ep_suffices_stages (fun hb => eua_stages hb.radix (hc hb)) k D hd hs hg

end EPAggClose

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {f : Finset ℕ → ℝ} {I J : Finset ℕ} {A H K L G P W : ℕ}

noncomputable def emOwed (u v t : ℕ) (S V : Finset ℕ) :=
  (range v).filter (fun i => u+2^i ≤ t ∧ ecRoom S t (2^i) ∧ ecAnn V t i)

lemma emOutgoing (hl : i ≤ j) (hs : t+2^j ≤ w)
    (hx : ¬ecQuiet (epfSupport B u v x) (t+2^i) (t+2^j)) :
    ecOrd (epfSupport B t w x) (t+2^i) < ecOrd (epfSupport B t w x) (t+2^j) := by
  unfold ecQuiet at hx
  push Not at hx
  obtain ⟨y,hy,h₁,h₂⟩ := hx
  have he : y ∈ epfSupport B t w x :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨(Nat.le_add_right _ _).trans h₁,h₂.trans_le hs⟩,
      (mem_filter.mp hy).2⟩
  exact (emOrd_mono _ h₁).trans_lt (ecOrd_strict he h₂)

lemma emIncoming (hs : u+2^j ≤ t) (ht : t < v) (hr : ecRoom S t (2^j))
    (hx : ¬ecQuiet (epfSupport B u v x) (t+2^i) (t+2^j)) :
    ecOrd (emOwed u v t S (epfSupport B u v x)) i <
      ecOrd (emOwed u v t S (epfSupport B u v x)) j := by
  have hh : ∃ l, i ≤ l ∧ l < j ∧ ecAnn (epfSupport B u v x) t l :=
    by_contra fun h => hx (ecAnn_between h)
  obtain ⟨l,h₁,h₂,h⟩ := hh
  have he : l ∈ emOwed u v t S (epfSupport B u v x) := by
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) h₂.le
    have := Nat.lt_two_pow_self (n:=j)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,ecRoom_mono hr hu,h⟩
  exact (emOrd_mono _ h₁).trans_lt (ecOrd_strict he h₂)

lemma emOutgoing_test (hr : ∀ b ∈ B, 2 ≤ b) (hd : emDistinct x y t C)
    (hi : i ≤ j) (hu : u ≤ t) (hs : t+2^j ≤ w) (hv : w ≤ v)
    (he : ¬ emTrial B t (2^i) (2^j) C) :
    ecOrd (epfSupport B t w x) (t+2^i) + ecOrd (epfSupport B t w y) (t+2^i) <
    ecOrd (epfSupport B t w x) (t+2^j) + ecOrd (epfSupport B t w y) (t+2^j) := by
  have hh := Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 2) hi) t
  by_cases hx : ecQuiet (epfSupport B u v x) (t+2^i) (t+2^j)
  · apply Nat.add_lt_add_of_le_of_lt (emOrd_mono _ hh)
    exact emOutgoing hi hs (fun hy => he (emTrial_of_quiet hr hd hx hy hu (hs.trans hv)))
  exact Nat.add_lt_add_of_lt_of_le (emOutgoing hi hs hx) (emOrd_mono _ hh)

lemma emIncoming_test (hr : ∀ b ∈ B, 2 ≤ b) (hd : emDistinct x y t C)
    (hi : i ≤ j) (hs : u+2^j ≤ t) (hv : t+2^j ≤ v) (hS : ecRoom S t (2^j)) (hT : ecRoom T t (2^j))
    (he : ¬ emTrial B t (2^i) (2^j) C) :
    ecOrd (emOwed u v t S (epfSupport B u v x)) i +
      ecOrd (emOwed u v t T (epfSupport B u v y)) i <
    ecOrd (emOwed u v t S (epfSupport B u v x)) j +
      ecOrd (emOwed u v t T (epfSupport B u v y)) j := by
  have := Nat.two_pow_pos j
  by_cases hx : ecQuiet (epfSupport B u v x) (t+2^i) (t+2^j)
  · apply Nat.add_lt_add_of_le_of_lt (emOrd_mono _ hi)
    exact emIncoming hs (by omega) hT
      (fun hy => he (emTrial_of_quiet hr hd hx hy (by omega) hv))
  exact Nat.add_lt_add_of_lt_of_le (emIncoming hs (by omega) hS hx) (emOrd_mono _ hi)

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {f : Finset ℕ → ℝ} {I J : Finset ℕ} {A H K L G P W : ℕ}

def emCharges (B : Finset ℕ) (C A G : ℕ) :=
  ∀ u v t w : ℕ, ∀ S T : Finset ℕ, ∀ x y z p : ℝ,
    u ≤ t → t+G ≤ w → w < v → ecDepth v (t+1) = ecDepth v w →
    ecRoom S w (w-t) → ecRoom T w (w-t) →
    emDistinct x y t C → emDistinct z p w C →
    A ≤ ((epfSupport B t w x).card+(epfSupport B t w y).card) +
      (emDebit u v w S (epfSupport B u v z) + emDebit u v w T (epfSupport B u v p))

lemma emCharges_aux (h : emTests B C K) (hr : ∀ b ∈ B, 2 ≤ b)
    (hu : u ≤ t) (h₁ : 2^j ≤ w-t) (h₂ : w-t ≤ 2^n) (hv : w+2^j ≤ v)
    (hS : ecRoom S w (w-t)) (hT : ecRoom T w (w-t))
    (ha : emDistinct x y t C) (hb : emDistinct z p w C) :
    j ≤ evCost K n * (((epfSupport B t w x).card+(epfSupport B t w y).card) +
      (emDebit u v w S (epfSupport B u v z) + emDebit u v w T (epfSupport B u v p)) + 1) := by
  let a := fun i => ecOrd (epfSupport B t w x) (t+2^i) + ecOrd (epfSupport B t w y) (t+2^i)
  let b := fun i => ecOrd (emOwed u v w S (epfSupport B u v z)) i +
    ecOrd (emOwed u v w T (epfSupport B u v p)) i
  have hh (i l) (hi : i ≤ l) : t+2^i ≤ t+2^l :=
    Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hi) _
  have hma : Monotone a := fun i l hi => Nat.add_le_add (emOrd_mono _ (hh i l hi))
    (emOrd_mono _ (hh i l hi))
  have hmb : Monotone b := fun _ _ hi => Nat.add_le_add (emOrd_mono _ hi) (emOrd_mono _ hi)
  have he (i) (hi : i+evCost K n ≤ j) :
      a i + b i < a (i+evCost K n) + b (i+evCost K n) := by
    have hl := Nat.le_add_right i (evCost K n)
    have h₃ := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    have h₄ := h₃.trans h₁
    have h₅ := Nat.two_pow_pos (i+evCost K n)
    rcases h t w i n h₄ (h₂.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))
      with hx|hy
    · exact Nat.add_lt_add_of_lt_of_le (emOutgoing_test (w:=w) (v:=v) hr ha hl hu (by omega) (by omega) hx)
        (hmb hl)
    exact Nat.add_lt_add_of_le_of_lt (hma hl) (emIncoming_test (u:=u) (v:=v) hr hb hl (by omega) (by omega)
      (ecRoom_mono hS h₄) (ecRoom_mono hT h₄) hy)
  apply (evRate (fun i => a i + b i) (hma.add hmb) (evCost_pos _ _) he).trans
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  exact (Nat.sub_le _ _).trans (Nat.add_le_add
    (Nat.add_le_add (emOrd_le _ _) (emOrd_le _ _))
    (Nat.add_le_add (emOrd_le _ _) (emOrd_le _ _)))

lemma emCharges_exists (h : emTests B C K) (hr : ∀ b ∈ B, 2 ≤ b) (A : ℕ) :
    ∃ G : ℕ, 1 ≤ G ∧ emCharges B C A G := by
  obtain ⟨G,hG,hg⟩ := emRadii K 0 (A+1)
  refine ⟨G,hG,?_⟩
  intro u v t w S T x y z p hu ht hv hd hS hT ha hb
  let n := Nat.log 2 (w-t)+1
  let j := evCost K n * (A+1)
  have he : 4*j+1 ≤ Nat.log 2 (w-t) := by
    refine le_trans ?_ (hg (w-t) (by omega))
    have hh := Nat.mul_le_mul_right (evCost K n) (Nat.le_mul_of_pos_right (A+1)
      (pow_pos (emWeight_pos (w-t)) 2))
    unfold j
    rw [mul_comm (evCost K n)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (hh.trans (Nat.le_add_left _ _))) _
  have h₁ := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show j ≤ Nat.log 2 (w-t) by omega)).trans (Nat.pow_log_le_self _ (by omega))
  have h₂ := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (w-t)).le
  have hh := emCharges_aux h hr hu h₁ h₂ (emDepth_room hv hd he) hS hT ha hb
  exact Nat.le_of_succ_le_succ (Nat.le_of_mul_le_mul_left hh (evCost_pos _ _))

lemma emTests_law (hl : ecLaw B a b D) (C : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ emTests B C K :=
  emTests_exists (hl.radix _ hl.left) (hl.radix _ hl.right) hl.left hl.right hl.independent C

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {W : Finset α} {E : α → α → Prop} {F : α → α}
    {A C D G H K L M N P R d h i j k l m n p r s t u v w : ℕ}
    {B I J S T U V Z : Finset ℕ} {x y z : ℝ} {a b : α → ℕ}
    {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

structure ezGraph (W : Finset α) (F : α → α) (E : α → α → Prop) : Prop where
  mem : ∀ x ∈ W, F x ∈ W
  inv : ∀ x ∈ W, F (F x) = x
  unique : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, E x z → E y z → x = y

def ezEnd (W : Finset α) (E : α → α → Prop) (x : α) := ¬ ∃ y ∈ W, E x y

noncomputable def ezExtra (W : Finset α) (F : α → α) (E : α → α → Prop)
    (b : α → ℕ) (A : ℕ) (x : α) :=
  (if ezEnd W E x then A else 0) +
    ∑ y ∈ W, if E x y then b y+b (F y) else 0

def ezRace (W : Finset α) (F : α → α) (E : α → α → Prop)
    (a b : α → ℕ) (A : ℕ) :=
  ∀ x ∈ W, ∀ y ∈ W, E x y → ∀ z ∈ W, E (F x) z →
    A ≤ a x+a (F x)+(b y+b (F y)) ∨ A ≤ a x+a (F x)+(b z+b (F z))

lemma ezGraph.sum (h : ezGraph W F E) (b : α → ℕ) :
    ∑ x ∈ W, b (F x) = ∑ x ∈ W, b x :=
  sum_bij' (fun x _ => F x) (fun x _ => F x) h.mem h.mem h.inv h.inv (fun _ _ => rfl)

lemma ezGraph.past (h : ezGraph W F E) (b : α → ℕ) :
    (∑ x ∈ W, ∑ y ∈ W, if E x y then b y+b (F y) else 0) ≤ 2*∑ x ∈ W, b x := by
  rw [sum_comm,two_mul,←h.sum b]
  have he : (∑ y ∈ W, b (F y)) + ∑ y ∈ W, b (F y) = ∑ y ∈ W, (b y+b (F y)) := by
    rw [sum_add_distrib,h.sum]
  rw [he]
  apply sum_le_sum
  intro y hy
  rw [←sum_filter,sum_const,smul_eq_mul]
  have hc : (W.filter (fun x => E x y)).card ≤ 1 :=
    card_le_one.mpr fun x hx z hz => h.unique _ (mem_filter.mp hx).1 _ (mem_filter.mp hz).1 y hy
      (mem_filter.mp hx).2 (mem_filter.mp hz).2
  exact (Nat.mul_le_mul_right _ hc).trans_eq (one_mul _)

lemma ezExtra.edge {x y : α} (hy : y ∈ W) (he : E x y) :
    b y+b (F y) ≤ ezExtra W F E b A x := by
  unfold ezExtra
  apply le_add_left
  apply le_trans _ (single_le_sum (f:=fun y => if E x y then b y+b (F y) else 0)
    (fun _ _ => Nat.zero_le _) hy)
  rw [ite_eq_left he]

lemma ezRace.step (h : ezRace W F E a b A) (x) (hx : x ∈ W) :
    A ≤ a x+a (F x)+(ezExtra W F E b A x + ezExtra W F E b A (F x)) := by
  by_cases h₁ : ezEnd W E x
  · rw [ezExtra,ite_eq_left h₁]
    omega
  by_cases h₂ : ezEnd W E (F x)
  · rw [ezExtra,ezExtra,ite_eq_left h₂]
    omega
  obtain ⟨y,hy,hxy⟩ := not_not.mp h₁
  obtain ⟨z,hz,hxz⟩ := not_not.mp h₂
  have hh := h _ hx _ hy hxy _ hz hxz
  have ha := ezExtra.edge (F:=F) (A:=A) (b:=b) hy hxy
  have hb := ezExtra.edge (F:=F) (A:=A) (b:=b) hz hxz
  omega

lemma ezRace.total (h : ezRace W F E a b A) (hg : ezGraph W F E) :
    A*W.card ≤ 2*((∑ x ∈ W, a x) + A*(W.filter (ezEnd W E)).card +
      2*∑ x ∈ W, b x) := by
  have hh := sum_le_sum h.step
  rw [sum_const,smul_eq_mul,Nat.mul_comm W.card,sum_add_distrib,sum_add_distrib,
    sum_add_distrib,hg.sum a,hg.sum (ezExtra W F E b A)] at hh
  have hu : ∑ x ∈ W, ezExtra W F E b A x ≤
      A*(W.filter (ezEnd W E)).card + 2*∑ x ∈ W, b x := by
    unfold ezExtra
    rw [sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_comm]
    exact Nat.add_le_add_left (hg.past b) _
  omega

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {W : Finset α} {E : α → α → Prop} {F : α → α}
    {A C D G H K L M N P R d h i j k l m n p r s t u v w : ℕ}
    {B I J S T U V Z : Finset ℕ} {x y z : ℝ} {a b : α → ℕ}
    {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

structure ezFixed (I : Finset ℕ) (g : Finset ℕ → Finset ℕ) : Prop where
  subset : ∀ S ⊆ I, g S ⊆ I
  stable : ∀ S ⊆ I, ∀ T ⊆ I, ∀ i ∈ I, eySame S T i → (i ∈ g S ↔ i ∈ g T)

def ezNodes (I : Finset ℕ) (g : Finset ℕ → Finset ℕ) :=
  I.powerset.biUnion fun S => (g S).image (Prod.mk S)

lemma ezNodes.mem {a : Finset ℕ × ℕ} : a ∈ ezNodes I g ↔ a.1 ⊆ I ∧ a.2 ∈ g a.1 := by
  rcases a with ⟨S,i⟩
  simp [ezNodes]

lemma ezNodes.sum (I : Finset ℕ) (g : Finset ℕ → Finset ℕ) (a : Finset ℕ × ℕ → ℕ) :
    ∑ x ∈ ezNodes I g, a x = ∑ S ∈ I.powerset, ∑ i ∈ g S, a (S,i) := by
  unfold ezNodes
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro S _
    rw [sum_image]
    intro i _ j _ h
    exact (Prod.mk.inj h).2
  intro S _ T _ hn
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,he⟩ := mem_image.mp hy
  exact hn (Prod.mk.inj he).1.symm

lemma ezNodes.card (I : Finset ℕ) (g : Finset ℕ → Finset ℕ) :
    (ezNodes I g).card = ∑ S ∈ I.powerset, (g S).card := by
  simpa using ezNodes.sum I g (fun _ => 1)

def ezEdge (S : Finset ℕ) (i j : ℕ) := i < j ∧ ∀ l ∈ S, i < l → j ≤ l

def ezMove (g : Finset ℕ → Finset ℕ) (x y : Finset ℕ × ℕ) :=
  x.1 = y.1 ∧ ezEdge (g x.1) x.2 y.2

def ezSwap (x : Finset ℕ × ℕ) := (eyFlip x.1 x.2,x.2)

lemma ezFixed.toggle (h : ezFixed I g) (hs : S ⊆ I) (hi : i ∈ g S) :
    eyFlip S i ⊆ I ∧ i ∈ g (eyFlip S i) := by
  have hh := h.subset _ hs hi
  have ht := eyFlip_sub hs hh
  exact ⟨ht,(h.stable _ hs _ ht _ hh (eyFlip_same _ _)).mp hi⟩

lemma ezFixed.graph (h : ezFixed I g) :
    ezGraph (ezNodes I g) ezSwap (ezMove g) := by
  constructor
  · intro x hx
    obtain ⟨hs,hi⟩ := ezNodes.mem.mp hx
    exact ezNodes.mem.mpr (h.toggle hs hi)
  · rintro ⟨S,i⟩ _
    simp [ezSwap,eyFlip_flip]
  rintro ⟨S,i⟩ hx ⟨T,j⟩ hy ⟨U,l⟩ _ ⟨he,h₁,h₂⟩ ⟨he',h₃,h₄⟩
  change S = U at he
  change T = U at he'
  subst S T
  have hi : i ∈ g U := (ezNodes.mem.mp hx).2
  have hj : j ∈ g U := (ezNodes.mem.mp hy).2
  rcases lt_trichotomy i j with hh|hh|hh
  · exact False.elim (h₃.not_ge (h₂ _ hj hh))
  · rw [hh]
  exact False.elim (h₁.not_ge (h₄ _ hi hh))

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {W : Finset α} {E : α → α → Prop} {F : α → α}
    {A C D G H K L M N P R d h i j k l m n p r s t u v w : ℕ}
    {B I J S T U V Z : Finset ℕ} {x y z : ℝ} {a b : α → ℕ}
    {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

lemma ezEdge.exists (hs : j ∈ S) (hi : i < j) : ∃ t ∈ S, ezEdge S i t := by
  let T := S.filter (i < ·)
  have hn : T.Nonempty := ⟨j,mem_filter.mpr ⟨hs,hi⟩⟩
  have ht := mem_filter.mp (T.min'_mem hn)
  exact ⟨_,ht.1,ht.2,fun _ ha hb => T.min'_le _ (mem_filter.mpr ⟨ha,hb⟩)⟩

lemma ezNodes.last (I : Finset ℕ) (g : Finset ℕ → Finset ℕ) :
    ((ezNodes I g).filter (ezEnd (ezNodes I g) (ezMove g))).card ≤ I.powerset.card := by
  let F := (ezNodes I g).filter (ezEnd (ezNodes I g) (ezMove g))
  have he (S) (i) (hi : (S,i) ∈ F) (j) (hj : j ∈ g S) : j ≤ i := by
    by_contra! h
    obtain ⟨t,ht,he⟩ := ezEdge.exists hj h
    have hh := mem_filter.mp hi
    exact hh.2 ⟨(S,t),ezNodes.mem.mpr ⟨(ezNodes.mem.mp hh.1).1,ht⟩,rfl,he⟩
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    exact mem_powerset.mpr (ezNodes.mem.mp (mem_filter.mp hx).1).1
  rintro ⟨S,i⟩ hi ⟨T,j⟩ hj h
  change S = T at h
  subst T
  have h₁ := he S i hi j (ezNodes.mem.mp (mem_filter.mp hj).1).2
  have h₂ := he S j hj i (ezNodes.mem.mp (mem_filter.mp hi).1).2
  exact Prod.ext rfl (le_antisymm h₂ h₁)

lemma ezFixed.before (h : ezFixed I g) (hs : S ⊆ I) (hi : i ∈ g S) (hj : j ∈ g S)
    (he : ezEdge (g S) i j) :
    i ∈ g (eyFlip S j) ∧ ezEdge (g (eyFlip S j)) i j := by
  have hy := (h.toggle hs hj).1
  have hh (l) (hl : l < j) (hl' : l ∈ I) : l ∈ g S ↔ l ∈ g (eyFlip S j) :=
    h.stable _ hs _ hy _ hl' ((eyFlip_same S j).mono hl.le)
  refine ⟨(hh i he.1 (h.subset _ hs hi)).mp hi,he.1,?_⟩
  intro l hl hil
  by_contra! hlj
  exact hlj.not_ge (he.2 l ((hh l hlj (h.subset _ hy hl)).mpr hl) hil)

lemma ezSelected_room {τ : ℕ → ℕ} (ht : StrictMonoOn τ (S : Set ℕ))
    (hi : i ∈ S) (hj : j ∈ S) (he : ezEdge S i j) :
    ecRoom (S.image τ) (τ j) (τ j-τ i) := by
  intro t h hh
  obtain ⟨l,hl,rfl⟩ := mem_image.mp h
  have h₁ := ht hi hj he.1
  have h₂ : l ≤ i := le_of_not_gt (fun hl' =>
    hh.not_ge (ht.monotoneOn hj hl (he.2 l hl hl')))
  have := ht.monotoneOn hl hi h₂
  omega

lemma ezSelected_base {τ : ℕ → ℕ} (ht : StrictMonoOn τ (S : Set ℕ))
    (hi : i ∈ S) (hj : j ∈ S) (he : ezEdge S i j) (hu : u ≤ τ i) :
    ecBase u (S.image τ) (τ j) = τ i+1 := by
  have hh := ezSelected_room ht hi hj he
  have hi' := ht hi hj he.1
  apply le_antisymm
  · apply max_le (by omega)
    apply Finset.sup_le_iff.mpr
    intro w hw
    obtain ⟨hw,hl⟩ := mem_filter.mp hw
    have := hh w hw hl
    change w+1 ≤ _
    omega
  exact (le_sup (f:=Nat.succ) (mem_filter.mpr ⟨mem_image_of_mem τ hi,hi'⟩)).trans
    (le_max_right _ _)

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {W : Finset α} {E : α → α → Prop} {F : α → α}
    {A C D G H K L M N P R d h i j k l m n p r s t u v w : ℕ}
    {B I J S T U V Z : Finset ℕ} {x y z : ℝ} {a b : α → ℕ}
    {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

noncomputable def ezFuture (B : Finset ℕ) (u v : ℕ) (f : Finset ℕ → ℝ)
    (g : Finset ℕ → Finset ℕ) (S : Finset ℕ) (i : ℕ) :=
  (epfSupport B u v (f S)).filter fun t =>
    emMark B u v f S i ≤ t ∧
    ∃ j ∈ g S, ezEdge (g S) i j ∧ t < emMark B u v f S j

noncomputable def ezOut (B : Finset ℕ) (u v : ℕ) (f : Finset ℕ → ℝ)
    (g : Finset ℕ → Finset ℕ) (x : Finset ℕ × ℕ) :=
  (ezFuture B u v f g x.1 x.2).card

lemma ezFixed.order (h : ezFixed I g) (F : emForest B u v k G K H I f) (hs : S ⊆ I) :
    StrictMonoOn (emMark B u v f S) (↑(g S) : Set ℕ) :=
  (F.order hs).mono (h.subset _ hs)

lemma ezFixed.interval (h : ezFixed I g) (F : emForest B u v k G K H I f)
    (hs : S ⊆ I) (hi : i ∈ g S) (hj : j ∈ g S) (he : ezEdge (g S) i j) :
    (epfSupport B (emMark B u v f S i) (emMark B u v f S j) (f S)).card ≤
      ezOut B u v f g (S,i) := by
  apply card_le_card
  intro t ht
  obtain ⟨hl,hh⟩ := mem_Ico.mp (mem_filter.mp ht).1
  have hu := F.start hs (h.subset _ hs hi)
  have hv := F.end_time hs (h.subset _ hs hj)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hu.trans hl,hh.trans hv⟩,
    (mem_filter.mp ht).2⟩,hl,j,hj,he,hh⟩

lemma ezFixed.outgoing (h : ezFixed I g) (F : emForest B u v k G K H I f)
    (hs : S ⊆ I) (hb : ejBill B u v w k P D (f S)) :
    ∑ i ∈ g S, ezOut B u v f g (S,i) ≤ P := by
  let R := ezFuture B u v f g S
  have hd (i) (hi : i ∈ g S) (j) (hj : j ∈ g S) (he : i < j) : Disjoint (R i) (R j) := by
    apply disjoint_left.mpr
    intro t ht ht'
    obtain ⟨_,l,hl,he',hh⟩ := (mem_filter.mp ht).2
    exact hh.not_ge (((h.order F hs).monotoneOn hl hj (he'.2 _ hj he)).trans
      (mem_filter.mp ht').2.1)
  have hd' : (↑(g S) : Set ℕ).PairwiseDisjoint R := by
    intro i hi j hj hh
    rcases hh.lt_or_gt with he|he
    · exact hd _ hi _ hj he
    exact (hd _ hj _ hi he).symm
  change ∑ i ∈ g S, (R i).card ≤ P
  rw [←card_biUnion hd']
  apply le_trans _ hb.local_cost
  apply card_le_card
  intro t ht
  obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
  obtain ⟨hf,_,j,hj,_,he⟩ := mem_filter.mp ht
  have hw := hb.mark (mem_range.mp (F.range (h.subset _ hs hj)))
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp hf).1).1,he.trans hw⟩,
    (mem_filter.mp hf).2⟩

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {W : Finset α} {E : α → α → Prop} {F : α → α}
    {A C D G H K L M N P R d h i j k l m n p r s t u v w : ℕ}
    {B I J S T U V Z : Finset ℕ} {x y z : ℝ} {a b : α → ℕ}
    {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

noncomputable def ezTrack (B : Finset ℕ) (u v : ℕ) (f : Finset ℕ → ℝ)
    (g : Finset ℕ → Finset ℕ) (S : Finset ℕ) := (g S).image (emMark B u v f S)

noncomputable def ezToll (u v A : ℕ) (S V : Finset ℕ) (t : ℕ) :=
  emDebit u v t S V + A*(ecDepth v (ecBase u S t)-ecDepth v t)

noncomputable def ezIn (B : Finset ℕ) (u v A : ℕ) (f : Finset ℕ → ℝ)
    (g : Finset ℕ → Finset ℕ) (x : Finset ℕ × ℕ) :=
  ezToll u v A (ezTrack B u v f g x.1) (epfSupport B u v (f x.1)) (emMark B u v f x.1 x.2)

lemma ezTrack.image (h : ezFixed I g) (F : emForest B u v k G K H I f)
    (hs : S ⊆ I) (a : ℕ → ℕ) :
    ∑ i ∈ g S, a (emMark B u v f S i) =
      ∑ t ∈ ezTrack B u v f g S, a t := by
  rw [ezTrack,sum_image (h.order F hs).injOn]

lemma ezFixed.incoming (h : ezFixed I g) (F : emForest B u v k G K H I f)
    (hs : S ⊆ I) (hb : ejBill B u v w k P D (f S)) (A : ℕ) :
    ∑ i ∈ g S, ezIn B u v A f g (S,i) ≤ P + A*D := by
  let T := ezTrack B u v f g S
  have ht : T ⊆ Ico u w := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have hh := h.subset _ hs hi
    exact mem_Ico.mpr ⟨F.start hs hh,hb.mark (mem_range.mp (F.range hh))⟩
  have hc : T.card ≤ k := card_image_le.trans ((card_le_card
    ((h.subset _ hs).trans F.range)).trans_eq (card_range _))
  have hd := ecDepth_sum (S:=T) (u:=u) (w:=w) v (fun _ hx =>
    ⟨(mem_Ico.mp (ht hx)).1,(mem_Ico.mp (ht hx)).2.le⟩)
  have he : ∑ i ∈ g S, ezIn B u v A f g (S,i) =
      ∑ t ∈ T, ezToll u v A T (epfSupport B u v (f S)) t :=
    ezTrack.image h F hs (ezToll u v A T (epfSupport B u v (f S)))
  rw [he]
  unfold ezToll
  rw [sum_add_distrib,←mul_sum]
  exact Nat.add_le_add (hb.crossing _ ht hc) (Nat.mul_le_mul_left _ (hd.trans hb.terminal))

lemma ezFixed.decrement (h : ezFixed I g) (F : emForest B u v k G K H I f)
    (hs : S ⊆ I) (hi : i ∈ g S) (hj : j ∈ g S)
    (he : ezEdge (g S) i j) (A : ℕ)
    (hd : ecDepth v (emMark B u v f S i + 1) ≠ ecDepth v (emMark B u v f S j)) :
    A ≤ ezIn B u v A f g (S,j) := by
  have ht : emMark B u v f S i+1 ≤ emMark B u v f S j := h.order F hs hi hj he.1
  have hh := ecDepth_anti v ht
  have hc := ezSelected_base (h.order F hs) hi hj he (F.start hs (h.subset _ hs hi))
  unfold ezIn ezToll ezTrack
  dsimp only
  rw [hc]
  exact le_add_left (Nat.le_mul_of_pos_right _ (by omega))

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {W : Finset α} {E : α → α → Prop} {F : α → α}
    {A C D G H K L M N P R d h i j k l m n p r s t u v w : ℕ}
    {B I J S T U V Z : Finset ℕ} {x y z : ℝ} {a b : α → ℕ}
    {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

def ezApart (B : Finset ℕ) (u v L : ℕ) (I : Finset ℕ) (f : Finset ℕ → ℝ)
    (g : Finset ℕ → Finset ℕ) :=
  ∀ S ⊆ I, ∀ i ∈ g S, ∀ j ∈ g S, i < j →
    emMark B u v f S i + L ≤ emMark B u v f S j

lemma ezIn.debit (B : Finset ℕ) (u v A : ℕ) (f : Finset ℕ → ℝ)
    (g : Finset ℕ → Finset ℕ) (S : Finset ℕ) (i : ℕ) :
    emDebit u v (emMark B u v f S i) (ezTrack B u v f g S) (epfSupport B u v (f S)) ≤
      ezIn B u v A f g (S,i) := Nat.le_add_right _ _

lemma ezFixed.near (h : ezFixed I g) (F : emForest B u v k G K H I f)
    (hs : S ⊆ I) (hi : i ∈ g S) (hj : j ∈ g S)
    (he : ezEdge (g S) i j) :
    ecRoom (ezTrack B u v f g (eyFlip S j)) (emMark B u v f S j)
      (emMark B u v f S j - emMark B u v f S i) := by
  obtain ⟨hl,hh⟩ := h.before hs hi hj he
  obtain ⟨ht,hj'⟩ := h.toggle hs hj
  have hh' := ezSelected_room (h.order F ht) hl hj' hh
  have hf := F.fixed hs ht (h.subset _ hs hi) ((eyFlip_same S j).mono he.1.le)
  rw [emMark_flip,←hf] at hh'
  exact hh'

lemma ezFixed.later (h : ezFixed I g) (F : emForest B u v k G K H I f)
    (hs : S ⊆ I) (hi : i ∈ g S) (hj : j ∈ g (eyFlip S i))
    (he : ezEdge (g (eyFlip S i)) i j) (ht : t ≤ emMark B u v f (eyFlip S i) j) :
    (epfSupport B (emMark B u v f S i) t (f (eyFlip S i))).card ≤
      ezOut B u v f g (eyFlip S i,i) := by
  obtain ⟨hs',hi'⟩ := h.toggle hs hi
  apply le_trans _ (h.interval F hs' hi' hj he)
  rw [emMark_flip]
  exact card_le_card (filter_subset_filter _ (Ico_subset_Ico_right ht))

lemma ezFixed.early (h : ezFixed I g) (F : emForest B u v k G K H I f)
    (hr : ∀ b ∈ B, 2 ≤ b) (hG : emLag B+1 ≤ G) (hH : emHorizon B K ≤ H)
    (hc : emCharges B (emHorizon B K) A L) (hp : ezApart B u v L I f g)
    (hs : S ⊆ I) (hi : i ∈ g S) (hj : j ∈ g S) (hl : l ∈ g (eyFlip S i))
    (he : ezEdge (g S) i j) (he' : ezEdge (g (eyFlip S i)) i l)
    (ht : emMark B u v f S j ≤ emMark B u v f (eyFlip S i) l) :
    A ≤ ezOut B u v f g (S,i)+ezOut B u v f g (eyFlip S i,i)+
      (ezIn B u v A f g (S,j)+ezIn B u v A f g (eyFlip S j,j)) := by
  by_cases hd : ecDepth v (emMark B u v f S i + 1) = ecDepth v (emMark B u v f S j)
  · have hi' := h.subset _ hs hi
    have hj' := h.subset _ hs hj
    have hh := hc u v _ _ _ _ _ _ _ _ (F.start hs hi') (hp S hs _ hi _ hj he.1)
      (F.end_time hs hj') hd (ezSelected_room (h.order F hs) hi hj he)
      (h.near F hs hi hj he) (F.genuine hs hi' hr hG hH) (F.genuine hs hj' hr hG hH)
    apply hh.trans
    have hz := ezIn.debit B u v A f g (eyFlip S j) j
    rw [emMark_flip] at hz
    exact Nat.add_le_add (Nat.add_le_add (h.interval F hs hi hj he)
      (h.later F hs hi hl he' ht)) (Nat.add_le_add (ezIn.debit _ _ _ _ _ _ _ _) hz)
  exact le_add_left (le_add_right (h.decrement F hs hi hj he A hd))

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {W : Finset α} {E : α → α → Prop} {F : α → α}
    {A C D G H K L M N P R d h i j k l m n p r s t u v w : ℕ}
    {B I J S T U V Z : Finset ℕ} {x y z : ℝ} {a b : α → ℕ}
    {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

lemma ezFixed.race (h : ezFixed I g) (F : emForest B u v k G K H I f)
    (hr : ∀ b ∈ B, 2 ≤ b) (hG : emLag B+1 ≤ G) (hH : emHorizon B K ≤ H)
    (hc : emCharges B (emHorizon B K) A L) (hp : ezApart B u v L I f g) :
    ezRace (ezNodes I g) ezSwap (ezMove g) (ezOut B u v f g) (ezIn B u v A f g) A := by
  rintro ⟨S,i⟩ hx ⟨T,j⟩ hy ⟨he,hij⟩ ⟨U,l⟩ hz ⟨he',hil⟩
  change S = T at he
  change eyFlip S i = U at he'
  subst T U
  obtain ⟨hs,hi⟩ := ezNodes.mem.mp hx
  have hj : j ∈ g S := (ezNodes.mem.mp hy).2
  have hl : l ∈ g (eyFlip S i) := (ezNodes.mem.mp hz).2
  rcases le_total (emMark B u v f S j) (emMark B u v f (eyFlip S i) l) with ht|ht
  · exact Or.inl (h.early F hr hG hH hc hp hs hi hj hl hij hil ht)
  right
  obtain ⟨ht',hi'⟩ := h.toggle hs hi
  have hh : j ∈ g (eyFlip (eyFlip S i) i) := by rwa [eyFlip_flip]
  have hh' : ezEdge (g (eyFlip (eyFlip S i) i)) i j := by rw [eyFlip_flip];exact hij
  have ht'' : emMark B u v f (eyFlip S i) l ≤ emMark B u v f (eyFlip (eyFlip S i) i) j :=
    by rwa [eyFlip_flip]
  have he := h.early F hr hG hH hc hp ht' hi' hl hh hil hh' ht''
  rw [eyFlip_flip,add_comm (ezOut _ _ _ _ _ _)] at he
  exact he

def ezAdmits (B : Finset ℕ) (u v k P D : ℕ) (I : Finset ℕ) (f : Finset ℕ → ℝ) :=
  ∀ S ⊆ I, ∃ w, ejBill B u v w k P D (f S)

lemma ezFixed.total (h : ezFixed I g) (F : emForest B u v k G K H I f)
    (hr : ∀ b ∈ B, 2 ≤ b) (hG : emLag B+1 ≤ G) (hH : emHorizon B K ≤ H)
    (hc : emCharges B (emHorizon B K) A L) (hp : ezApart B u v L I f g)
    (hb : ezAdmits B u v k P D I f) :
    A*(∑ S ∈ I.powerset, (g S).card) ≤
      I.powerset.card*(6*P + A*(4*D+2)) := by
  have he := (h.race F hr hG hH hc hp).total h.graph
  rw [ezNodes.card,ezNodes.sum,ezNodes.sum] at he
  have hh := Nat.mul_le_mul_left A (ezNodes.last I g)
  have ho := sum_le_sum (s:=I.powerset) fun S hS =>
    h.outgoing F (mem_powerset.mp hS) (hb _ (mem_powerset.mp hS)).choose_spec
  have hi := sum_le_sum (s:=I.powerset) fun S hS =>
    h.incoming F (mem_powerset.mp hS) (hb _ (mem_powerset.mp hS)).choose_spec A
  rw [sum_const,smul_eq_mul] at hi ho
  linarith only [he,hh,ho,hi]

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {W : Finset α} {E : α → α → Prop} {F : α → α}
    {A C D G H K L M N P R d h i j k l m n p r s t u v w : ℕ}
    {B I J S T U V Z : Finset ℕ} {x y z : ℝ} {a b : α → ℕ}
    {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

noncomputable def ezSelect (B : Finset ℕ) (u v L : ℕ) (J : Finset ℕ)
    (f : Finset ℕ → ℝ) (S : Finset ℕ) :=
  J.filter fun i => ∀ j ∈ J, j < i → emMark B u v f S j + L ≤ emMark B u v f S i

noncomputable def ezLong (B : Finset ℕ) (u v L : ℕ) (J : Finset ℕ)
    (f : Finset ℕ → ℝ) (S : Finset ℕ) :=
  J.filter fun i => ∀ j ∈ J, i < j → emMark B u v f S i + L ≤ emMark B u v f S j

lemma ezSelect.fixed (F : emForest B u v k G K H I f) (hJ : J ⊆ I) (L : ℕ) :
    ezFixed I (ezSelect B u v L J f) := by
  refine ⟨fun _ _ => (filter_subset _ _).trans hJ,?_⟩
  intro S hs T ht i hi he
  rw [ezSelect,ezSelect,mem_filter,mem_filter,F.fixed hs ht hi he]
  exact and_congr_right (fun _ => forall_congr' fun j =>
    forall_congr' fun hj => forall_congr' fun hj' => by
      rw [F.fixed hs ht (hJ hj) (he.mono hj'.le)])

lemma ezSelect.apart (B : Finset ℕ) (u v L : ℕ) (I J : Finset ℕ) (f : Finset ℕ → ℝ) :
    ezApart B u v L I f (ezSelect B u v L J f) :=
  fun _ _ _ hi _ hj h => (mem_filter.mp hj).2 _ (mem_filter.mp hi).1 h

lemma ezSelect.compare (F : emForest B u v k G K H I f) (hJ : J ⊆ I) (hs : S ⊆ I) (L : ℕ) :
    (ezLong B u v L J f S).card ≤ (ezSelect B u v L J f S).card := by
  let W := ezLong B u v L J f S
  let Q := ({0} : Finset ℕ) ∪ (ezSelect B u v L J f S).image Nat.succ
  rcases J.eq_empty_or_nonempty with h|h
  · simp [ezLong,h]
  let i := J.min' h
  have hi : i ∈ ezSelect B u v L J f S :=
    mem_filter.mpr ⟨J.min'_mem h, fun j hj hh => False.elim (hh.not_ge (J.min'_le j hj))⟩
  let P (a b : ℕ) := (ezEdge J a b ∧ b ∈ J) ∨ (b = i ∧ ∀ j ∈ J, j ≤ a)
  have he (a) (ha : a ∈ W) : ∃ b ∈ ezSelect B u v L J f S, P a b := by
    by_cases hn : ∃ j ∈ J, a < j
    · obtain ⟨j,hj,haj⟩ := hn
      obtain ⟨b,hb,hab⟩ := ezEdge.exists hj haj
      refine ⟨b,mem_filter.mpr ⟨hb,?_⟩,Or.inl ⟨hab,hb⟩⟩
      intro c hc hcb
      have hca : c ≤ a := le_of_not_gt (fun h => hcb.not_ge (hab.2 _ hc h))
      exact (Nat.add_le_add_right ((F.order hs).monotoneOn (hJ hc)
        (hJ (mem_filter.mp ha).1) hca) _).trans ((mem_filter.mp ha).2 _ hb hab.1)
    exact ⟨i,hi,Or.inr ⟨rfl,fun j hj => le_of_not_gt (fun h => hn ⟨j,hj,h⟩)⟩⟩
  choose! b hb hh using he
  apply card_le_card_of_injOn b hb
  intro a ha c hc he
  have ha' := (mem_filter.mp (show a ∈ W from ha)).1
  have hc' := (mem_filter.mp (show c ∈ W from hc)).1
  have hp := hh c hc
  rw [←he] at hp
  rcases hh a ha with ⟨⟨h₁,h₂⟩,_⟩|⟨h₁,h₂⟩ <;>
    rcases hp with ⟨⟨h₃,h₄⟩,_⟩|⟨h₃,h₄⟩
  · rcases lt_trichotomy a c with h|h|h
    · exact False.elim (h₃.not_ge (h₂ _ hc' h))
    · exact h
    exact False.elim (h₁.not_ge (h₄ _ ha' h))
  · exact False.elim (h₁.not_ge (h₃.trans_le (J.min'_le a ha')))
  · exact False.elim (h₃.not_ge (h₁.trans_le (J.min'_le c hc')))
  exact le_antisymm (h₄ _ ha') (h₂ _ hc')

end
end
