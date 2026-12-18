import Conjectures.TriangleLogSaving.Ix6.Sampling
import Conjectures.TriangleLogSaving.Ix6.Separation
import Conjectures.TriangleLogSaving.Ix6.Primes

-- Uniform control of the exceptional sets, choice of a row and phase recovery.

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


open Real
variable {P X J p q r s : ℕ} {ρ : ℝ} {t h g : ℝ} {φ : ℝ → ℝ}

lemma log_lip {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |Real.log x - Real.log y| ≤ |x-y| := by
  have hl : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → Real.log a-Real.log b ≤ |a-b| := by
    intro a b ha hb
    have ha' : 0 < a := by linarith
    have hb' : 0 < b := by linarith
    rw [← Real.log_div ha'.ne' hb'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha' hb')).trans ?_
    rw [← div_self hb'.ne', ← sub_div, div_le_iff₀ hb']
    exact le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) hb)
  exact abs_le.mpr ⟨by linarith [hl y x hy hx,abs_sub_comm y x],hl x y hx hy⟩

lemma cross_log (hp : 1 ≤ p) (hr : 1 ≤ r) (hpq : p < q) (hrs : r < s) :
    |lag p q - lag r s| * (p:ℝ)*r ≤ |(p:ℝ)*s-r*q| := by
  have h₁ : 1 ≤ (q:ℝ)/p := (one_le_div (by positivity)).mpr (by exact_mod_cast hpq.le)
  have h₂ : 1 ≤ (s:ℝ)/r := (one_le_div (by positivity)).mpr (by exact_mod_cast hrs.le)
  have hv := log_lip h₁ h₂
  calc
    _ ≤ |(q:ℝ)/p-s/r| * (p:ℝ)*r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (by positivity)) (by positivity)
    _ = _ := by
      rw [abs_sub_comm]
      have h₀ : ((s:ℝ)/r-q/p)*p*r = (p:ℝ)*s-r*q := by field_simp
      rw [← h₀, abs_mul (_ * (p:ℝ)),abs_mul (_ / (r:ℝ) - _),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r),abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]

lemma vel_move (hs : Smooth φ X) (hx : 0 < X) (ht : 0 ≤ t)
    (hh : win (t+h)) (hg : win (t+g)) :
    |vel φ X t h - vel φ X t g| ≤ 4*|h-g| := by
  unfold vel
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos
    (by positivity : 0 < (X:ℝ) * exp t),div_le_iff₀ (by positivity)]
  have hf := hs.slope _ hh _ hg
  rw [add_sub_add_left_eq_sub] at hf
  linarith only [hf,mul_le_mul_of_nonneg_left (ege ht) (by positivity : 0 ≤ (X:ℝ)*|h-g|)]

lemma code_error {u : ℝ} {k : ℤ} (_hP : 0 < P) (hr : r ≤ 2*P)
    (hu : (width P:ℝ)*|(p:ℝ)*u-2*π*k| ≤ 1) :
    |(r:ℝ)*(p*u-2*π*k)| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) hu
  exact_mod_cast (show r ≤ width P by unfold width; omega)

set_option maxHeartbeats 600000 in
lemma code_slope {k l : ℤ}
    (hc : Smooth φ X) (hX : 0 < X)
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hpq : p < q) (hrs : r < s)
    (hP : 0 < P) (hp' : p ≤ 2*P) (hr' : r ≤ 2*P)
    (ht : 0 ≤ t) (hh : win (t+lag p q)) (hg : win (t+lag r s))
    (hu : near φ X P p q t k) (hv : near φ X P r s t l)
    (hne : Grid.det (p,q) (r,s) ≠ 0) :
    |(p:ℤ)*l - r*k| ≤ 2 * |Grid.det (p,q) (r,s)| := by
  let u := vel φ X t (lag p q)
  let v := vel φ X t (lag r s)
  let D := |(p:ℝ)*s - r*q|
  have hD : 1 ≤ D := by
    have he := int_ge hne
    simpa [D,Grid.det] using he
  have h₁ := code_error hP hr' hu
  have h₂ := code_error hP hp' hv
  have h₃ : |(u-v)*p*r| ≤ 4*D := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
    have hf : |u-v| ≤ 4*|lag p q-lag r s| := vel_move hc hX ht hh hg
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (by unfold D; linarith only [cross_log hp hr hpq hrs])
  have hz : |2*π*((p:ℝ)*l - r*k)| ≤ 4*D+2 := by
    change |(r:ℝ)*(p*u-2*π*k)| ≤ 1 at h₁
    change |(p:ℝ)*(r*v-2*π*l)| ≤ 1 at h₂
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π)] at hz
  have hl : |(p:ℝ)*l - r*k| ≤ 2*D := by
    linarith only [hD,hz,
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg ((p:ℝ)*l-r*k))]
  unfold D at hl
  unfold Grid.det
  exact_mod_cast hl

end Scan.Wave
end

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


open Real
variable {P X J p q : ℕ} {ρ t E δ : ℝ} {φ : ℝ → ℝ} {a : ℕ → ℂ} {A B : Finset ℕ}

def spurious (φ : ℝ → ℝ) (a : ℕ → ℂ) (P X J : ℕ) (ρ t : ℝ) (x : ℕ × ℕ) :=
  t + lag x.1 x.2 + 2/(J:ℝ) ≤ L ∧
  clean (noise φ a X) X P J x.1 x.2 ρ t ∧
  30*ρ < ‖wave φ (t+lag x.1 x.2)-twist φ a x.1 x.2*wave φ t‖

def Rare (P J : ℕ) (δ : ℝ) :=
  ∀ (A B : Finset ℕ), (P:ℝ)/(10000*Real.log P) ≤ A.card →
    (P:ℝ)/(10000*Real.log P) ≤ B.card →
  ∀ (s : Finset (ℕ × ℕ)) (k : ℕ × ℕ → ℤ),
    s ⊆ A ×ˢ B → Grid.Codes P (J+1) s k →
    (s.card:ℝ) ≤ δ * ((A.card:ℝ)*B.card)

lemma rare_spurious (hs : Params P X J ρ) (hc : Smooth φ X) (ha : UnitMult a)
    (pair : Primes.Pair P X A B (noise φ a X) E)
    (hr : Rare P J δ) (ht : 0 ≤ t) :
    (((A ×ˢ B).filter (spurious φ a P X J ρ t)).card:ℝ) ≤ δ * ((A.card:ℝ) * B.card) := by
  let S := (A ×ˢ B).filter (spurious φ a P X J ρ t)
  have hx : ∀ x ∈ S, x.1 ∈ A ∧ x.2 ∈ B := fun _ h => mem_product.mp (mem_filter.mp h).1
  have hp : ∀ x ∈ S, P ≤ x.1 ∧ x.1 ≤ 2*P :=
    fun x h => ⟨(pair.left _ (hx x h).1).2.1, (pair.left _ (hx x h).1).2.2.1⟩
  have hq : ∀ x ∈ S, P ≤ x.2 ∧ x.2 ≤ 2*P :=
    fun x h => ⟨(pair.right _ (hx x h).2).2.1,(pair.right _ (hx x h).2).2.2.1⟩
  have ho : ∀ x ∈ S, x.1 < x.2 :=
    fun x h => (pair.span _ (hx x h).1 _ (hx x h).2).1
  have hu : ∀ x ∈ S, x.1.Prime ∧ x.2.Prime :=
    fun x h => ⟨(pair.left _ (hx x h).1).1,(pair.right _ (hx x h).2).1⟩
  have hw : ∀ x ∈ S, win (t+lag x.1 x.2) := by
    intro x h
    have hh := (lag_prop (hu x h).1.pos (ho x h).le).1
    have hh' := (mem_filter.mp h).2.1
    exact ⟨add_nonneg ht hh, (le_add_of_nonneg_right (by positivity)).trans hh'⟩
  have hex : ∀ x ∈ S, ∃ k : ℤ, near φ X P x.1 x.2 t k ∧ ((J+1:ℕ):ℤ) ∣ k ∧ k ≠ 0 := by
    intro x h
    obtain ⟨hw',hg,hf⟩ := (mem_filter.mp h).2
    obtain ⟨k,hk,hd,hc'⟩ := four_edges hs hc ha (hu x h).1.pos (hp x h).2
      (ho x h).le ht hw' hg
    exact ⟨k,hk,hd,fun e => hf.not_ge (hc' e)⟩
  choose! k hk using hex
  refine hr A B pair.cardA pair.cardB S k (filter_subset _ _) ⟨hp,hq,ho,hu,
    (fun x h => ⟨(hk x h).2.2,amplitude hs hc (hu x h).1.pos (ho x h).le ht (hw x h).2
      (hk x h).1⟩), (fun x h => (hk x h).2.1),?_⟩
  intro x h y h'
  by_cases hne : x = y
  · subst y; simp [Grid.det]
  exact code_slope hc hs.posX (hu x h).1.pos (hu y h').1.pos (ho x h) (ho y h')
    hs.posP (hp x h).2 (hp y h').2 ht (hw x h) (hw y h') (hk x h).1 (hk y h').1
    (Grid.det_ne (hu x h).1 (hu x h).2 (ho x h) (hu y h').1 hne)

end Scan.Wave
end

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


variable {P X J p q N M : ℕ} {ρ E δ : ℝ} {φ : ℝ → ℝ} {a : ℕ → ℂ} {A B : Finset ℕ}

def badAt (φ : ℝ → ℝ) (a : ℕ → ℂ) (P X J N M p q : ℕ) (ρ : ℝ) :=
  (Icc 0 M).filter (fun i => spurious φ a P X J ρ (grid N i) (p,q))

lemma half_row {K : ℝ} (h : ℕ → ℕ → ℝ)
    (hk : 0 < K) (ha : A.Nonempty) (hn : ∀ p q, 0 ≤ h p q)
    (havg : (∑ p ∈ A, ∑ q ∈ B, h p q) ≤ K*(A.card:ℝ)*B.card) :
    ∃ p ∈ A, ∃ Q ⊆ B, B.card ≤ 2*Q.card ∧ ∀ q ∈ Q, h p q ≤ 2*K := by
  have hp : ∃ p ∈ A, (∑ q ∈ B, h p q) ≤ K*B.card := by
    by_contra! hn'
    have hh := sum_lt_sum_of_nonempty ha hn'
    rw [sum_const,nsmul_eq_mul] at hh
    linarith
  obtain ⟨p,hp,h₁⟩ := hp
  let Q := B.filter fun q => h p q ≤ 2*K
  let T := B.filter fun q => ¬h p q ≤ 2*K
  have hu : ((T.card:ℝ)*(2*K)) ≤ K*B.card := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum (s := T) (fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le)).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q _ _ => hn p q)).trans h₁)
  have hc : T.card*2 ≤ B.card := by
    have hv : (T.card:ℝ)*2 ≤ B.card :=
      le_of_mul_le_mul_right (by linarith only [hu]) hk
    exact_mod_cast hv
  have hcnt : Q.card + T.card = B.card := card_filter_add_card_filter_not _
  exact ⟨p,hp,Q,filter_subset _ _,by omega, fun q hq => (mem_filter.mp hq).2⟩

lemma thin (hs : Params P X J ρ) (hc : Smooth φ X) (ha : UnitMult a)
    (pair : Primes.Pair P X A B (noise φ a X) E)
    (hr : Rare P J δ) (hd : 0 < δ) (hm : M+1 ≤ N) :
    ∃ p ∈ A, ∃ Q ⊆ B, B.card ≤ 2*Q.card ∧ ∀ q ∈ Q,
      ((badAt φ a P X J N M p q ρ).card:ℝ) ≤ 2*(δ*N) := by
  have hP : 1 < P := by have := hs.jp; have := hs.bj; omega
  have hp := Real.log_pos (by exact_mod_cast hP : 1 < (P:ℝ))
  have hA : A.Nonempty := by
    have h : 0 < (A.card:ℝ) := lt_of_lt_of_le (by positivity) pair.cardA
    exact card_pos.mp (by exact_mod_cast h)
  have hN : 0 < N := by omega
  refine half_row (K := δ*N) (fun p q => ((badAt φ a P X J N M p q ρ).card:ℝ))
    (by positivity) hA (by intros; positivity) ?_
  let b := fun (x : ℕ × ℕ) (i : ℕ) =>
    if spurious φ a P X J ρ (grid N i) x then (1:ℝ) else 0
  have hb : ∀ i ∈ Icc 0 M,
      ∑ x ∈ A ×ˢ B, b x i ≤ δ * ((A.card:ℝ)*B.card) := by
    intro i _
    have h := rare_spurious hs hc ha pair hr (t := grid N i) (by unfold grid; positivity)
    unfold b
    rw [← sum_filter,sum_const, nsmul_eq_mul,mul_one]
    exact h
  have ht : ∀ p q, ((badAt φ a P X J N M p q ρ).card:ℝ) =
      ∑ i ∈ Icc 0 M, b (p,q) i := by
    intro p q
    unfold b badAt
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [ht]
  have hprod := sum_product (s := A) (t := B) (f := fun x => ∑ i ∈ Icc 0 M, b x i)
  rw [← hprod, sum_comm]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hM : ((Icc 0 M).card:ℝ) ≤ N := by exact_mod_cast (by simp; omega : (Icc 0 M).card ≤ N)
  linarith only [mul_le_mul_of_nonneg_right hM
    (by positivity : 0 ≤ δ*((A.card:ℝ)*B.card))]

end Scan.Wave
end

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


variable {P X J p q N R M : ℕ} {ρ E δ : ℝ} {φ : ℝ → ℝ} {a : ℕ → ℂ}
     {A B : Finset ℕ}

def unclean (φ : ℝ → ℝ) (a : ℕ → ℂ) (N M P X J p q : ℕ) (ρ : ℝ) :=
  (Icc 0 M).filter fun i => ¬ clean (noise φ a X) X P J p q ρ (grid N i)

lemma cost_const (z : ℕ → ℝ) (hz : ∀ k, 0 ≤ z k)
    (he : 0 < E) (hb : ∑ k ∈ Primes.box X, z k ≤ E)
    (hp : p ≤ J+1) : (p:ℝ) * Primes.cost X p z ≤ (10000001+J)*E := by
  have h₁ : Primes.cost X p z ≤ E := le_trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hz i)) hb
  have h₂ : (p:ℝ) ≤ 10000001+J := by
    linarith [show (p:ℝ) ≤ J+1 by exact_mod_cast hp]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans
    (mul_le_mul_of_nonneg_right h₂ he.le)

set_option maxHeartbeats 600000 in
lemma misses (hs : Params P X J ρ) (hr : 1 ≤ R)
    (pair : Primes.Pair P X A B (noise φ a X) E) (hp : p ∈ A) (hq : q ∈ B)
    (hd : 0 < δ) (he : 0 < E) (he' : (10000001+J)*E ≤ δ * ρ^2 * X / 1000)
    (hb : ∑ k ∈ Primes.box X, noise φ a X k ≤ E) :
    ((unclean φ a (R*X) M P X J p q ρ).card:ℝ) ≤ 4*δ*((R*X:ℕ):ℝ) := by
  let z := noise φ a X
  let f := fail z (R*X) M X (width P)
  have h₁ := (pair.left p hp)
  have h₂ := (pair.right q hq)
  have hpq := (pair.span p hp q hq).1
  have hh := (lag_prop h₁.1.pos hpq.le).1
  have hj := hs.posJ
  have hnn : ∀ k, 0 ≤ z k := noise_nn _ _ _
  have hext : ∀ k, k ∉ Primes.box X → z k = 0 := by
    intro k hk; simp [z,noise,hk]
  have hc := sample_count z R X M (width P)
  have hp₁ : (p:ℝ)*Primes.cost X p z ≤ δ*ρ^2*X/1000 := by
    exact h₁.2.2.2.trans ((mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) J] :
      (10000000:ℝ) ≤ 10000001+J) he.le).trans he')
  have hq₁ : (q:ℝ)*Primes.cost X q z ≤ δ*ρ^2*X/1000 := by
    exact h₂.2.2.2.trans ((mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) J] :
      (10000000:ℝ) ≤ 10000001+J) he.le).trans he')
  have hj₁ := (cost_const z hnn he hb (Nat.le_succ J)).trans he'
  have hj₂ := (cost_const z hnn he hb (le_refl (J+1))).trans he'
  have hA := hc p q ρ 0 δ hr hs.posX hs.wpos h₁.1.pos hpq.le hs.posρ le_rfl hd hnn hext hp₁ hq₁
  have hB := hc p q ρ (rise J) δ hr hs.posX hs.wpos h₁.1.pos hpq.le hs.posρ (rise_prop hj).1
    hd hnn hext hp₁ hq₁
  have hC := hc J (J+1) ρ 0 δ hr hs.posX hs.wpos hj (Nat.le_succ _) hs.posρ le_rfl hd hnn
    hext hj₁ hj₂
  have hD := hc J (J+1) ρ (lag p q) δ hr hs.posX hs.wpos hj (Nat.le_succ _) hs.posρ hh hd
    hnn hext hj₁ hj₂
  let u := f p q ρ 0
  let v := f p q ρ (rise J)
  let w := f J (J+1) ρ 0
  let y := f J (J+1) ρ (lag p q)
  have hsub : unclean φ a (R*X) M P X J p q ρ ⊆ (u ∪ v) ∪ (w ∪ y) := by
    intro i hi
    rw [unclean,mem_filter,clean] at hi
    have or₄ {A B C D : Prop} (hn : ¬ (A ∧ B ∧ C ∧ D)) :
        (¬A ∨ ¬B) ∨ (¬C ∨ ¬D) := by tauto
    simp only [u,v,w,y,f,fail,z,mem_union,mem_filter,add_zero]
    rcases or₄ hi.2 with (h|h)|(h|h)
    · exact Or.inl (Or.inl ⟨hi.1,h⟩)
    · exact Or.inl (Or.inr ⟨hi.1,h⟩)
    · exact Or.inr (Or.inl ⟨hi.1,h⟩)
    · exact Or.inr (Or.inr ⟨hi.1,h⟩)
  have hcnt : (unclean φ a (R*X) M P X J p q ρ).card ≤
      (u.card+v.card)+(w.card+y.card) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have h' := (Nat.cast_le (α := ℝ)).mpr hcnt
  simp only [Nat.cast_add] at h'
  refine h'.trans ?_
  have h := add_le_add (add_le_add hA hB) (add_le_add hC hD)
  exact h.trans (le_of_eq (by ring))

end Scan.Wave
end

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


def endAt (N : ℕ) := ⌊(N:ℝ)*L⌋₊
def jump (N p q : ℕ) := ⌊(N:ℝ)*lag p q⌋₊
def sampled (φ : ℝ → ℝ) (N : ℕ) (i : ℕ) := wave φ (grid N i)

variable {N i p q J R X : ℕ} {φ : ℝ → ℝ}

lemma bounds (hn : 10000 ≤ N) : N ≤ 6*endAt N ∧ 3*endAt N ≤ N := by
  have hn' : 10000 ≤ (N:ℝ) := by exact_mod_cast hn
  have h := Nat.floor_le (show 0 ≤ (N:ℝ)*L from mul_nonneg (Nat.cast_nonneg _)
    (by linarith [L_ge]))
  have h' := Nat.lt_floor_add_one ((N:ℝ)*L)
  have hi := mul_le_mul_of_nonneg_left L_ge (Nat.cast_nonneg N)
  have hj := mul_le_mul_of_nonneg_left L_le (Nat.cast_nonneg N)
  unfold endAt
  exact ⟨by exact_mod_cast (show (N:ℝ) ≤ 6*(⌊(N:ℝ)*L⌋₊:ℝ) by linarith),
    by exact_mod_cast (show 3*(⌊(N:ℝ)*L⌋₊:ℝ) ≤ N by linarith)⟩

lemma jumpsize (hn : 10000 ≤ N) (hh : 1/200 ≤ lag p q) (hg : lag p q ≤ 1/50) :
    N ≤ 250*jump N p q ∧ 40*jump N p q ≤ N := by
  have hn' : 10000 ≤ (N:ℝ) := by exact_mod_cast hn
  have h : (jump N p q:ℝ) ≤ N*lag p q :=
    Nat.floor_le (mul_nonneg (by positivity) (by linarith))
  have h' : (N:ℝ)*lag p q < jump N p q+1 := Nat.lt_floor_add_one _
  have hi := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N)
  have hj := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg N)
  exact ⟨by exact_mod_cast (show (N:ℝ) ≤ 250*jump N p q by linarith),
    by exact_mod_cast (show 40*(jump N p q:ℝ) ≤ N by linarith)⟩

lemma grid_mem (hn : 0 < N) (hi : i ≤ endAt N) : win (grid N i) := by
  unfold grid
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm]
  exact (Nat.cast_le.mpr hi).trans (Nat.floor_le (mul_nonneg (by positivity) (by linarith [L_ge])))

lemma rounded (hn : 0 < N) (hl : 0 ≤ lag p q) (i : ℕ) :
    |grid N (i+jump N p q)-(grid N i+lag p q)| ≤ 1/(N:ℝ) := by
  have h : (jump N p q:ℝ) ≤ N*lag p q := Nat.floor_le (mul_nonneg (by positivity) hl)
  have h' : (N:ℝ)*lag p q < jump N p q+1 := Nat.lt_floor_add_one _
  unfold grid
  push_cast
  rw [abs_le]
  constructor <;> field_simp <;> linarith

lemma step (hs : Smooth φ X) (hr : 1 ≤ R) (hx : 1 ≤ X) (hi : i < endAt (R*X)) :
    ‖sampled φ (R*X) (i+1) - sampled φ (R*X) i‖ ≤ 1/(R:ℝ) := by
  have hn : 0 < R*X := by positivity
  refine (wave_lip hs _ (grid_mem hn hi) _ (grid_mem hn hi.le)).trans ?_
  rw [show grid (R*X) (i+1)-grid (R*X) i=1/((R:ℝ)*X) by unfold grid; push_cast; ring,
      abs_of_pos (by positivity)]
  exact le_of_eq (by field_simp)

def fringe (N J p q : ℕ) := (Icc 0 (endAt N-jump N p q)).filter fun i =>
  L < grid N i + lag p q + 2/(J:ℝ)

lemma fringe_count {δ : ℝ} (hn : 10000 ≤ N) (hj : 0 < J) (hd : 1/(J:ℝ) ≤ δ)
    (he : 1 ≤ δ*N) (hh : 1/200 ≤ lag p q) (hg : lag p q ≤ 1/50) :
    ((fringe N J p q).card:ℝ) ≤ 5*δ*N := by
  have hn0 : 0 < N := by omega
  have hn' : 0 < (N:ℝ) := by positivity
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hd
  let d := 1+2*δ*N
  have gap : ∀ x ∈ fringe N J p q, ∀ y ∈ fringe N J p q, (x:ℝ)-y ≤ d := by
    intro x h₁ y h₂
    have hx := (mem_Icc.mp (mem_filter.mp h₁).1).2
    have hy := (mem_filter.mp h₂).2
    have hr := (jumpsize hn hh hg).2
    have hm := (bounds hn).1
    have hu := (grid_mem hn0 (show x+jump N p q ≤ endAt N by omega)).2
    have hw := (abs_le.mp (rounded hn0 (show 0 ≤ lag p q by linarith) x)).1
    have hj' : 2/(J:ℝ) ≤ 2*δ := by rw [show 2/(J:ℝ) = 2*(1/J) by ring]; linarith
    have hv : grid N x-grid N y ≤ 1/(N:ℝ)+2*δ := by linarith
    unfold grid at hv
    field_simp at hv
    unfold d
    linarith
  have hc := Grid.diameter_card (fringe N J p q) ⌈d⌉₊ (by
    intro x hx y hy
    have h := (gap x hx y hy).trans (Nat.le_ceil d)
    exact_mod_cast h)
  have hc' : ((fringe N J p q).card:ℝ) ≤ (⌈d⌉₊:ℝ)+1 := by exact_mod_cast hc
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ d by unfold d; positivity)
  unfold d at *
  linarith

end Scan.Wave
end

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


variable {N R X P J p q : ℕ} {ρ δ : ℝ} {φ : ℝ → ℝ} {a : ℕ → ℂ}

lemma estimate {S U : Finset ℕ} {d : ℕ → ℝ}
    (hn : S.card ≤ N) (he : (U.card:ℝ) ≤ 11*(δ*N))
    (hd : 0 ≤ δ) (hb : ∀ i ∈ S, d i ≤ 4)
    (hl : ∀ i ∈ S, i ∉ U → d i ≤ 4*δ) :
    ∑ i ∈ S, d i ≤ 100*δ*N := by
  have ht : ∑ i ∈ S, d i ≤ ∑ i ∈ S, (4*δ + if i ∈ U then (4:ℝ) else 0) := by
    apply sum_le_sum
    intro i hi
    split
    · linarith [hb i hi]
    · rw [add_zero]; exact hl i hi (by assumption)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at ht
  have hs : (S.card:ℝ) ≤ N := by exact_mod_cast hn
  have hg : ((S.filter (· ∈ U)).card:ℝ) ≤ U.card :=
    Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2))
  linarith only [ht,hg,he,mul_le_mul_of_nonneg_right hs hd,
    mul_nonneg hd (Nat.cast_nonneg N)]

lemma pointwise {i : ℕ} (hr : 1 ≤ R) (hx : 1 ≤ X)
    (hc : Smooth φ X) (hh : 1/200 ≤ lag p q) (hg : lag p q ≤ 1/50)
    (hn : 10000 ≤ R*X) (hρ : 30*ρ ≤ 1/(R:ℝ))
    (hi : i ∈ Icc 0 (endAt (R*X)-jump (R*X) p q))
    (hw : grid (R*X) i + lag p q + 2/(J:ℝ) ≤ L)
    (hfit : ‖wave φ (grid (R*X) i+lag p q)-twist φ a p q*wave φ (grid (R*X) i)‖ ≤ 30*ρ) :
    ‖sampled φ (R*X) (i+jump (R*X) p q) - twist φ a p q*sampled φ (R*X) i‖^2
      ≤ 4*(1/(R:ℝ)^2) := by
  have hp : 0 < R*X := by positivity
  have h₁ := (bounds hn).1
  have h₂ := (jumpsize hn hh hg).2
  have hi' := (mem_Icc.mp hi).2
  have ht := grid_mem hp (show i+jump (R*X) p q ≤ endAt (R*X) by omega)
  have hs : win (grid (R*X) i+lag p q) :=
    ⟨add_nonneg (by unfold grid; positivity) (by linarith),
      (le_add_of_nonneg_right (by positivity)).trans hw⟩
  have hm := wave_lip hc _ ht _ hs
  have hstep := hm.trans (mul_le_mul_of_nonneg_left
    (rounded hp (by linarith : 0 ≤ lag p q) i) (by positivity))
  rw [Nat.cast_mul,show (X:ℝ)*(1/((R:ℝ)*X))=1/(R:ℝ) by field_simp] at hstep
  have hv := norm_sub_le_norm_sub_add_norm_sub
    (sampled φ (R*X) (i+jump (R*X) p q)) (wave φ (grid (R*X) i+lag p q))
    (twist φ a p q*sampled φ (R*X) i)
  have hf := hv.trans (add_le_add hstep (hfit.trans hρ))
  rw [show 4*(1/(R:ℝ)^2) = (1/(R:ℝ)+1/R)^2 by ring]
  exact pow_le_pow_left₀ (norm_nonneg _) hf 2

lemma bad_card {U V W : Finset ℕ} (hu : (U.card:ℝ) ≤ 5*δ*N)
    (hv : (V.card:ℝ) ≤ 4*δ*N) (hw : (W.card:ℝ) ≤ 2*(δ*N)) :
    ((U ∪ V ∪ W).card:ℝ) ≤ 11*(δ*N) := by
  have hc : (U ∪ V ∪ W).card ≤ (U.card+V.card)+W.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have h := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at h
  linarith

end Scan.Wave
end

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


variable {P X J R : ℕ} {ρ E δ : ℝ} {φ : ℝ → ℝ} {a : ℕ → ℂ} {A B : Finset ℕ}

structure Mesh (R X J : ℕ) (ρ δ E : ℝ) : Prop where
  hr : 1 ≤ R
  hn : 10000*R^2 ≤ R*X
  hj : 1/(J:ℝ) ≤ δ
  hρ : 30*ρ ≤ 1/(R:ℝ)
  dh : δ = 1/(R:ℝ)^2
  he : 0 < E
  small : (10000001+J)*E ≤ δ * ρ^2 * X / 1000

lemma Mesh.large (h : Mesh R X J ρ δ E) : 10000 ≤ R*X :=
  le_trans (Nat.le_mul_of_pos_right 10000 (by have := h.hr; positivity)) h.hn

lemma Mesh.pos (h : Mesh R X J ρ δ E) : 0 < δ := by
  rw [h.dh]; have := h.hr; positivity

lemma Mesh.one (h : Mesh R X J ρ δ E) : 1 ≤ δ*((R*X:ℕ):ℝ) := by
  have hr := h.hr
  rw [h.dh,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show R^2 ≤ R*X by have := h.hn; omega)

lemma shifted (hs : Params P X J ρ) (hc : Smooth φ X) (ha : UnitMult a)
    (pair : Primes.Pair P X A B (noise φ a X) E) (hm : Mesh R X J ρ δ E)
    (hb : ∑ k ∈ Primes.box X, noise φ a X k ≤ E)
    {p q : ℕ} (hp : p ∈ A) (hq : q ∈ B)
    (hbad : ((badAt φ a P X J (R*X) (endAt (R*X)) p q ρ).card:ℝ)
        ≤ 2*(δ*((R*X:ℕ):ℝ))) :
    ShiftError (sampled φ (R*X)) (endAt (R*X)) (jump (R*X) p q) (twist φ a p q)
        ≤ 100*((R*X:ℕ):ℝ)/(R:ℝ)^2 := by
  let N := R*X
  let M := endAt N
  let U := fringe N J p q
  let V := unclean φ a N M P X J p q ρ
  let W := badAt φ a P X J N M p q ρ
  obtain ⟨_,hh,hg⟩ := pair.span p hp q hq
  have h₁ : (U.card:ℝ) ≤ 5*δ*N := fringe_count hm.large hs.posJ hm.hj hm.one hh hg
  have h₂ : (V.card:ℝ) ≤ 4*δ*N :=
    misses hs hm.hr pair hp hq hm.pos hm.he hm.small hb
  have h₃ := bad_card h₁ h₂ hbad
  have h₄ := (bounds hm.large).2
  have h₅ := hm.large
  have htw := unit_twist φ ha (pair.left p hp).1.pos (pair.right q hq).1.pos
  rw [show 100*((R*X:ℕ):ℝ)/(R:ℝ)^2 = 100*δ*((R*X:ℕ):ℝ) by rw [hm.dh]; ring]
  unfold ShiftError
  refine estimate ?_ h₃ hm.pos.le ?_ ?_
  · rw [Nat.card_Icc]; omega
  · intro i _
    have hnorm := norm_sub_le (sampled φ (R*X) (i+jump (R*X) p q))
      (twist φ a p q*sampled φ (R*X) i)
    simp only [sampled,norm_mul,wave_one,htw,mul_one] at hnorm
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by norm_num)
  · intro i hi hgood
    have h₀ : i ∈ Icc 0 M :=
      mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hi).2.trans (Nat.sub_le ..)⟩
    have hU : i ∉ U := fun ht => hgood (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl ht))))
    have hV : i ∉ V := fun ht => hgood (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr ht))))
    have hW : i ∉ W := fun ht => hgood (mem_union.mpr (Or.inr ht))
    have hw : grid N i+lag p q+2/(J:ℝ) ≤ L :=
      le_of_not_gt (fun h => hU (mem_filter.mpr ⟨hi,h⟩))
    have hcl : clean (noise φ a X) X P J p q ρ (grid N i) := by
      by_contra hu
      exact hV (mem_filter.mpr ⟨h₀,hu⟩)
    rw [hm.dh]
    apply pointwise hm.hr hs.posX hc hh hg hm.large hm.hρ hi hw
    exact le_of_not_gt (fun h => hW (mem_filter.mpr ⟨h₀,hw,hcl,h⟩))

end Scan.Wave
end

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


open Real

def ArcOK (P : ℕ) (γ : ℝ) : Prop :=
  ∀ (N p : ℕ) (Q : Finset ℕ), 1 ≤ N → (N:ℝ) ≤ (P:ℝ)^(13/2:ℝ) → 1 ≤ p →
    (∀ q ∈ Q, q.Prime ∧ P ≤ q ∧ q ≤ 2*P ∧ p < q) →
    (P:ℝ)/(20000*Real.log P) ≤ Q.card →
    Apart γ N Q (jump N p)

def Inverse (γ C : ℝ) (R : ℕ) :=
  ∀ (N M : ℕ) (Q : Finset ℕ) (r : ℕ → ℕ) (z u : ℕ → ℂ),
    10000*R^2 ≤ N → N ≤ 6*M → 3*M ≤ N → Q.Nonempty →
    (∀ j ≤ M, ‖u j‖ = 1) →
    (∀ j < M, ‖u (j+1) - u j‖ ≤ 1/(R:ℝ)) →
    (∀ q ∈ Q, N ≤ 250*r q ∧ 40*r q ≤ N ∧ ‖z q‖ = 1 ∧
      ShiftError u M (r q) (z q) ≤ 100*(N:ℝ)/(R:ℝ)^2) →
    Apart γ N Q r →
    ∃ θ b : ℝ, |θ| ≤ 4/(R:ℝ) ∧
      (∑ j ∈ Icc 0 M, ‖u j - charI (b+θ*j)‖^2) ≤ C*N/(R:ℝ)^2

lemma height {R X P : ℕ} (h₀ : R^2 ≤ P) (h₁ : X ≤ P^6) :
    ((R*X:ℕ):ℝ) ≤ (P:ℝ)^(13/2:ℝ) := by
  rw [show (13/2:ℝ) = (6:ℕ)+(1/2:ℝ) by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) (by norm_num),
    Real.rpow_natCast, ← Real.sqrt_eq_rpow,Nat.cast_mul,mul_comm (R:ℝ)]
  exact mul_le_mul (by exact_mod_cast h₁) (Real.le_sqrt_of_sq_le (by exact_mod_cast h₀))
    (by positivity) (by positivity)

variable {P X J R : ℕ} {ρ E δ C γ : ℝ} {φ : ℝ → ℝ} {a : ℕ → ℂ}
    {A B : Finset ℕ}

set_option maxHeartbeats 600000 in
lemma mesh_fit (hs : Params P X J ρ) (hc : Smooth φ X) (ha : UnitMult a)
    (pair : Primes.Pair P X A B (noise φ a X) E) (hm : Mesh R X J ρ δ E)
    (hb : ∑ k ∈ Primes.box X, noise φ a X k ≤ E)
    (hr : Rare P J δ) (hu : R^2 ≤ P) (hz : ArcOK P γ) (hi : Inverse γ C R) :
    ∃ θ b : ℝ, |θ| ≤ 4/(R:ℝ) ∧
      (∑ j ∈ Icc 0 (endAt (R*X)), ‖sampled φ (R*X) j - charI (b+θ*j)‖^2) ≤
        C*((R*X:ℕ):ℝ)/(R:ℝ)^2 := by
  have h₁ := hm.large
  obtain ⟨h₂,h₃⟩ := bounds h₁
  have hp₀ : 1 < P := by have := hs.bj; have := hs.jp; omega
  have hlog := Real.log_pos (by exact_mod_cast hp₀ : 1 < (P:ℝ))
  obtain ⟨p,hp,Q,hQ,hcard,hbad⟩ := thin hs hc ha pair hr hm.pos
    (show endAt (R*X)+1 ≤ R*X by omega)
  have hq : (P:ℝ)/(20000*Real.log P) ≤ Q.card := by
    rw [div_le_iff₀ (by positivity)]
    have hd := (div_le_iff₀ (by positivity)).mp pair.cardB
    have ht : (B.card:ℝ) ≤ 2*Q.card := by exact_mod_cast hcard
    linarith only [hd,mul_le_mul_of_nonneg_right ht hlog.le]
  have hn : Q.Nonempty := card_pos.mp (by
    exact_mod_cast (show 0 < (Q.card:ℝ) from lt_of_lt_of_le (by positivity) hq))
  have hpp := (pair.left p hp).1.pos
  refine hi (R*X) (endAt (R*X)) Q (jump (R*X) p) (twist φ a p) (sampled φ (R*X))
    hm.hn h₂ h₃ hn (fun _ _ => wave_one _ _) (fun _ => step hc hm.hr hs.posX) ?_ ?_
  · intro q h
    obtain ⟨_,h₄,h₅⟩ := pair.span p hp q (hQ h)
    have hd := jumpsize h₁ (p := p) (q := q) h₄ h₅
    exact ⟨hd.1,hd.2,unit_twist φ ha hpp (pair.right _ (hQ h)).1.pos,
      shifted hs hc ha pair hm hb hp (hQ h) (hbad q h)⟩
  · refine hz (R*X) p Q (by omega) (height hu pair.large) hpp ?_ hq
    intro q h
    obtain ⟨v,w,y,_⟩ := pair.right _ (hQ h)
    exact ⟨v,w,y,(pair.span _ hp _ (hQ h)).1⟩

lemma choices :
    ∃ γ C : ℝ, 1 ≤ C ∧ (∀ᶠ P : ℕ in atTop, ArcOK P γ) ∧
      (∀ᶠ R : ℕ in atTop, Inverse γ C R) := by
  obtain ⟨γ,hγ,hγ',hv⟩ := ix_apart ix_vdc
  obtain ⟨C,hC,hi⟩ := ix_recover γ hγ hγ'
  exact ⟨γ,C,hC,hv,hi⟩

end Scan.Wave
end

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


lemma lift_error (φ : ℝ → ℝ) (b t w : ℝ) :
    ‖charI (φ t) - charI (b+(w+deriv φ 0)*t)‖ =
    ‖wave φ t-charI (b+w*t)‖ := by
  have h : charI (b+(w+deriv φ 0)*t) = charI (b+w*t)*charI (deriv φ 0*t) := by
    rw [← char_add]; congr 1; ring
  have h' : charI (φ t) = wave φ t * charI (deriv φ 0*t) := (shift _ _).symm
  rw [h,h',← sub_mul,norm_mul,norm_charI,mul_one]

variable {P X J R : ℕ} {ρ E δ C γ ε : ℝ} {φ : ℝ → ℝ} {a : ℕ → ℂ}
    {A B : Finset ℕ}

lemma finish (hs : Params P X J ρ) (hc : Smooth φ X) (ha : UnitMult a)
    (pair : Primes.Pair P X A B (noise φ a X) E) (hm : Mesh R X J ρ δ E)
    (hb : ∑ k ∈ Primes.box X, noise φ a X k ≤ E)
    (hr : Rare P J δ) (hu : R^2 ≤ P) (hz : ArcOK P γ) (hi : Inverse γ C R)
    (hx : 16 ≤ X) (hR : 2 ≤ R) (hC : 1 ≤ C) (he : 100*C ≤ ε*R) :
    ∃ σ b : ℝ, |σ-deriv φ 0| ≤ 4*X ∧
      (∑ k ∈ Primes.box X,
        ‖charI (φ (coord X k))-charI (b+σ*coord X k)‖^2) ≤ ε*X := by
  obtain ⟨θ,b,ht,hfit⟩ := mesh_fit hs hc ha pair hm hb hr hu hz hi
  have hfit' := ix_back hx hR (wave φ) (wave_lip hc) θ b C hC ht (by
    unfold sampled grid endAt L at hfit
    simpa only [Nat.cast_mul] using hfit)
  refine ⟨θ*((R*X:ℕ):ℝ)+deriv φ 0,b,?_,?_⟩
  · rw [add_sub_cancel_right, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (R*X))]
    exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ((R*X:ℕ):ℝ))).trans
      (by push_cast; exact le_of_eq (by field_simp))
  · simp only [lift_error]
    refine hfit'.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg X)]

lemma choose_constants (he : 0 < ε) :
    ∃ (R J : ℕ) (γ C ρ δ η : ℝ), 2 ≤ R ∧ 1 ≤ C ∧ 0 < η ∧
      100*C ≤ ε*R ∧ Inverse γ C R ∧
      (∀ᶠ P : ℕ in atTop, Rare P J δ ∧ R^2 ≤ P ∧ ArcOK P γ ∧
        ∀ X : ℕ, P^5 ≤ X → Params P X J ρ) ∧
      (∀ᶠ X : ℕ in atTop, Mesh R X J ρ δ (η*X)) := by
  obtain ⟨γ,C,hC,hγ,hR⟩ := choices
  obtain ⟨R,hi,hr,h₁⟩ := (hR.and ((eventually_ge_atTop 2).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (100*C/ε)))).exists
  have hr' : (0:ℝ) < R := by positivity
  let δ := 1/(R:ℝ)^2
  let ρ := 1/(1000*(R:ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨J₀,hj⟩ := Grid.rare_codes δ hd
  let J := J₀+1000+R^2
  have hj₁ : 1000 ≤ J := by unfold J; omega
  have hj₂ : R^2 ≤ J := by unfold J; omega
  have hj₃ : J₀ ≤ J+1 := by unfold J; omega
  have hj₄ : 1/(J:ℝ) ≤ δ :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hj₂)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ ≤ 1/1000 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [show (2:ℝ) ≤ R by exact_mod_cast hr])
  let η := (δ*ρ^2/1000)/(10000001+(J:ℝ))
  have hn : 0 < η := by unfold η; positivity
  refine ⟨R,J,γ,C,ρ,δ,η,hr,hC,hn,by linarith [(div_le_iff₀ he).mp h₁],hi,?_,?_⟩
  · filter_upwards [hj _ hj₃, hγ, eventually_ge_atTop (R^2), eventually_ge_atTop (J+1),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (3000000/ρ)]
      with P hrare harc hR' hjp hP
    exact ⟨hrare,hR',harc,fun X hx => ⟨hj₁,hjp,hx,by linarith [(div_le_iff₀ hρ).mp hP],hρ'⟩⟩
  · filter_upwards [eventually_ge_atTop (10000*R)] with X hx
    have hx' : 0 < X := by omega
    refine ⟨by omega,by linarith [Nat.mul_le_mul_left R hx],hj₄,?_,rfl,by positivity,?_⟩
    · unfold ρ; field_simp; norm_num
    · unfold η
      exact le_of_eq (by field_simp)

end Scan.Wave
end

noncomputable section
namespace Scan.Wave
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


theorem phase_recovery (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X ≥ X₀,
    ∀ (φ : ℝ → ℝ), Smooth φ X → ∀ a : ℕ → ℂ, UnitMult a →
    (∑ k ∈ Primes.box X, noise φ a X k) ≤ η*X →
    ∃ σ b : ℝ, |σ-deriv φ 0| ≤ 4*X ∧
      (∑ k ∈ Primes.box X, ‖charI (φ (coord X k))-charI (b+σ*coord X k)‖^2) ≤ ε*X := by
  obtain ⟨R,J,γ,C,ρ,δ,η,hR,hC,hη,hsize,hi,hP,hX⟩ := choose_constants hε
  obtain ⟨M,hm⟩ := eventually_atTop.mp hP
  obtain ⟨X₀,hx⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (16:ℕ)).and (hX.and (Primes.pick M)))
  refine ⟨η,hη,X₀,(hx X₀ le_rfl).1,?_⟩
  intro X h φ hs a ha hz
  obtain ⟨hx',hmesh,hpick⟩ := hx X h
  obtain ⟨P,A,B,hmp,hh⟩ := hpick (noise φ a X) (η*X) (by positivity) (noise_nn _ _ _) hz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hm P hmp
  exact finish (h₄ X hh.small) hs ha hh hmesh hz h₁ h₂ h₃ hi hx' hR hC hsize

end Scan.Wave
end
