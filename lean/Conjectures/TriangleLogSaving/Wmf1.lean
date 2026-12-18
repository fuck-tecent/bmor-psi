import Mathlib

/-!
Each target belongs to the source reaching it with the least exponent.
For a fixed source the rival sets have sizes 0 through M-1 and are
pairwise disjoint. Thus every legal block width gives the same expected
charge and conditional variance at most M. A short initial segment
attains the lower bound up to endpoint errors and the total deviation.
-/

noncomputable section
namespace Block
open Finset
open scoped Classical

def H (M : ℕ) := 2^M
def G (M : ℕ) := range (H M)
def k (M : ℕ) := H M / M
def U (M : ℕ) := (G M).powersetCard (k M)

def jump (l x i : ℕ) :=
  let u := 2^((i/l+1)*l)
  x/u*u + (x+2^i) % u

def targets (M l : ℕ) (Y : Finset ℕ) :=
  Y.biUnion fun x => (range M).image (jump l x)

def best (M l : ℕ) (Y : Finset ℕ) :=
  sInf {z : ℕ | ∃ X ⊆ Y, 9*k M ≤ 20*X.card ∧ z = (targets M l X).card}

def rivals (M l x i : ℕ) :=
  (G M).filter (fun v => ∃ j < i, jump l v j = jump l x i)

def score (M l : ℕ) (Y : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ i ∈ range M, if Disjoint Y (rivals M l x i) then (1:ℝ) else 0

structure Legal (M l : ℕ) : Prop where
  pos : 1 ≤ l
  dvd : l ∣ M

end Block
end

noncomputable section
namespace Block
open Finset
open scoped Classical

variable {M l x v i j : ℕ}

def width (l i : ℕ) := 2^((i/l+1)*l)

lemma width_pos (l i : ℕ) : 0 < width l i := by
  unfold width
  positivity

lemma width_dvd (hl : Legal M l) (hi : i < M) : width l i ∣ H M := by
  exact pow_dvd_pow _ ((Nat.le_div_iff_mul_le hl.pos).mp
    (Nat.div_lt_div_of_lt_of_dvd hl.dvd hi))

lemma width_low (hl : 1 ≤ l) (i : ℕ) : 2^(i+1) ∣ width l i := by
  apply pow_dvd_pow
  rw [Nat.add_mul, one_mul]
  exact Nat.lt_div_mul_add hl

lemma jump_div (l x i : ℕ) : jump l x i / width l i = x / width l i := by
  let u := width l i
  change (x/u*u+(x+2^i) % u)/u = x/u
  rw [Nat.mul_comm (x/u), Nat.mul_add_div (width_pos l i),
    Nat.div_eq_of_lt (Nat.mod_lt _ (width_pos l i)), Nat.add_zero]

lemma jump_eq (l x i : ℕ) : jump l x i ≡ x+2^i [MOD width l i] := by
  let u := width l i
  change (x/u*u+(x+2^i) % u) % u = (x+2^i) % u
  rw [Nat.add_comm, Nat.mul_comm (x/u), Nat.add_mul_mod_self_left, Nat.mod_mod]

lemma jump_mem (hl : Legal M l) (hi : i < M) (hx : x ∈ G M) :
    jump l x i ∈ G M := by
  have h := Nat.div_lt_div_of_lt_of_dvd (width_dvd hl hi) (mem_range.mp hx)
  rw [← jump_div l x i] at h
  apply mem_range.mpr
  exact lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (width_pos l i)).mp h)
    (Nat.div_mul_le_self _ _)

lemma jump_inj (l i : ℕ) : Function.Injective (fun x => jump l x i) := by
  intro x y h
  change jump l x i = jump l y i at h
  have hq := jump_div l x i
  rw [h, jump_div] at hq
  have ht := jump_eq l x i
  rw [h] at ht
  have he := Nat.ModEq.add_right_cancel' (2^i) (ht.symm.trans (jump_eq l y i))
  change x % width l i = y % width l i at he
  calc
    x = _ := (Nat.mod_add_div x (width l i)).symm
    _ = y := by rw [he, ← hq, Nat.mod_add_div]

lemma jump_surj (hl : Legal M l) (hi : i < M) (hx : x ∈ G M) :
    ∃ v ∈ G M, jump l v i = x := by
  exact Finset.surjOn_of_injOn_of_card_le (s := G M) (t := G M)
    (fun v => jump l v i) (fun _ => jump_mem hl hi) (jump_inj l i).injOn le_rfl hx

lemma low (hl : 1 ≤ l) (x : ℕ) (h : j ≤ i) : jump l x i ≡ x [MOD 2^j] := by
  have a := (jump_eq l x i).of_dvd ((pow_dvd_pow 2 (show j ≤ i+1 by omega)).trans
    (width_low hl i))
  have b := (pow_dvd_pow (2:ℕ) h).modEq_zero_nat.add_left x
  rw [Nat.add_zero] at b
  exact a.trans b

lemma high (hl : 1 ≤ l) (x i : ℕ) : ¬ jump l x i ≡ x [MOD 2^(i+1)] := by
  intro he
  have h := ((jump_eq l x i).of_dvd (width_low hl i)).symm.trans he
  have hd := Nat.modEq_zero_iff_dvd.mp
    (Nat.ModEq.add_left_cancel' x (show x+2^i ≡ x+0 [MOD 2^(i+1)] by simpa using h))
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2:ℕ))).mp hd
  omega

lemma recover (hl : 1 ≤ l) {a b : ℕ}
    (h : j < i) (e : jump l v j = jump l x i)
    (h' : b < a) (e' : jump l v b = jump l x a) : j = b := by
  have key : ∀ j i b a, j < i → jump l v j = jump l x i →
      b < a → jump l v b = jump l x a → ¬j < b := by
    intro j i b a hj hji hb hba hjb
    have k := low hl v (show j+1 ≤ b by omega)
    rw [hba] at k
    apply high hl v j
    rw [hji]
    exact (low hl x hj).trans ((low hl x (show j+1 ≤ a by omega)).symm.trans k)
  exact le_antisymm (le_of_not_gt (key b a j i h' e' h e))
    (le_of_not_gt (key j i b a h e h' e'))

lemma shift_inj (hl : 1 ≤ l) (x : ℕ) : Function.Injective (jump l x) := by
  intro i j h
  rcases lt_trichotomy i j with h₁|h₁|h₁
  · exact False.elim (high hl x i (h.symm ▸ low hl x (show i+1 ≤ j from h₁) :
      jump l x i ≡ x [MOD 2^(i+1)]))
  · exact h₁
  · apply False.elim
    apply high hl x j
    rw [← h]
    exact low hl x h₁

lemma rivals_sub (hl : 1 ≤ l) (M x i : ℕ) : rivals M l x i ⊆ (G M).erase x := by
  intro v hv
  obtain ⟨hvg,j,hj,h⟩ := mem_filter.mp hv
  refine mem_erase.mpr ⟨?_,hvg⟩
  rintro rfl
  exact hj.ne (shift_inj hl _ h)

lemma rivals_disjoint (hl : 1 ≤ l) (M x : ℕ) (hne : i ≠ j) :
    Disjoint (rivals M l x i) (rivals M l x j) := by
  refine disjoint_left.mpr ?_
  intro v hv hw
  obtain ⟨_,b,hb,eb⟩ := mem_filter.mp hv
  obtain ⟨_,a,ha,ea⟩ := mem_filter.mp hw
  obtain rfl := recover hl hb eb ha ea
  exact hne (shift_inj hl x (eb.symm.trans ea))

lemma rivals_card (hl : Legal M l) (hx : x ∈ G M) (hi : i < M) :
    (rivals M l x i).card = i := by
  have ht : ∀ j ∈ range i, ∃ v ∈ G M, jump l v j = jump l x i :=
    fun _ hj => jump_surj hl ((mem_range.mp hj).trans hi) (jump_mem hl hi hx)
  choose! f hf he using ht
  have hh : rivals M l x i = (range i).image f := by
    ext v
    simp only [rivals, mem_filter, mem_image, mem_range]
    refine ⟨?_,?_⟩
    · rintro ⟨_,j,hj,eq⟩
      exact ⟨j,hj,jump_inj l j ((he j (mem_range.mpr hj)).trans eq.symm)⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨hf j (mem_range.mpr hj),j,hj,he j (mem_range.mpr hj)⟩
  rw [hh, card_image_of_injOn, card_range]
  intro j hj a ha e
  have eq := he j hj
  rw [e] at eq
  exact recover hl.pos (mem_range.mp hj) eq (mem_range.mp ha) (he a ha)

end Block
end

noncomputable section
namespace Block
open Finset
open scoped Classical

/- The elementary variance calculation is adapted from our WMD3 proof. -/
namespace DV
lemma choose_step {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (n-1).choose k * n = n.choose k * (n-k) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact Nat.choose_mul_succ_eq a k

lemma choose_corr {m n b k : ℕ} (hm : m ≤ n) (hb : b ≤ m) :
    (m-b).choose k * n.choose k ≤ m.choose k * (n-b).choose k := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases hk : m - (b+1) < k
    · rw [Nat.choose_eq_zero_of_lt hk,zero_mul]; exact Nat.zero_le _
    have h₁ := choose_step (n := m-b) (by omega) k
    have h₂ := choose_step (n := n-b) (by omega) k
    have h₃ : (m-b-k)*(n-b) ≤ (m-b)*(n-b-k) := by
      have h₄ := Nat.mul_le_mul_left k (show m-b ≤ n-b by omega)
      have h₅ : (m-b-k)* (n-b) + k*(n-b) = (m-b)*(n-b) := by
        rw [← add_mul,Nat.sub_add_cancel (by omega)]
      have h₆ : (m-b)*(n-b-k)+k*(m-b) = (m-b)*(n-b) := by
        rw [mul_comm k,← mul_add,Nat.sub_add_cancel (by omega)]
      omega
    rw [← Nat.sub_sub, ← Nat.sub_sub]
    apply Nat.le_of_mul_le_mul_right _
      (show 0 < (m-b)*(n-b) from Nat.mul_pos (by omega) (by omega))
    calc
      _ = ((m-b-1).choose k * (m-b)) * n.choose k * (n-b) := by ring
      _ = ((m-b).choose k * n.choose k) * ((m-b-k)*(n-b)) := by rw [h₁]; ring
      _ ≤ (m.choose k * (n-b).choose k) * ((m-b)*(n-b-k)) :=
        Nat.mul_le_mul (ih (by omega)) h₃
      _ = m.choose k * ((n-b).choose k * (n-b-k)) * (m-b) := by ring
      _ = _ := by rw [← h₂]; ring

variable {S A B I : Finset ℕ} {r : ℕ} {F : ℕ → Finset ℕ}

def miss (A Y : Finset ℕ) : ℝ := if Disjoint Y A then 1 else 0
def mass (S : Finset ℕ) (r : ℕ) (A : Finset ℕ) : ℝ :=
  ((S.card - A.card).choose r : ℝ)
def avg (S : Finset ℕ) (r : ℕ) (A : Finset ℕ) : ℝ :=
  mass S r A / (S.card.choose r : ℝ)
def emptyCount (I : Finset ℕ) (F : ℕ → Finset ℕ) (Y : Finset ℕ) : ℝ :=
  ∑ i ∈ I, miss (F i) Y
def center (S : Finset ℕ) (r : ℕ) (I : Finset ℕ) (F : ℕ → Finset ℕ) : ℝ :=
  ∑ i ∈ I, avg S r (F i)

lemma miss_count (h : A ⊆ S) (r : ℕ) :
    ∑ Y ∈ S.powersetCard r, miss A Y = mass S r A := by
  have he : (S.powersetCard r).filter (fun Y => Disjoint Y A) = (S \ A).powersetCard r := by
    ext Y
    rw [mem_filter,mem_powersetCard,mem_powersetCard]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨fun y hy => mem_sdiff.mpr ⟨h₁ hy,disjoint_left.mp h₃ hy⟩,h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨fun _ hy => (mem_sdiff.mp (h₁ hy)).1,h₂⟩,
        disjoint_left.mpr (fun _ hy => (mem_sdiff.mp (h₁ hy)).2)⟩
  unfold miss
  rw [← sum_filter, he, sum_const,card_powersetCard,card_sdiff_of_subset h]
  simp [mass]

lemma miss_both (Y A B : Finset ℕ) : miss A Y * miss B Y = miss (A ∪ B) Y := by
  simp only [miss,disjoint_union_right]
  by_cases ha : Disjoint Y A <;> by_cases hb : Disjoint Y B <;> simp [ha,hb]

lemma mass_corr (h : A ⊆ S) (g : B ⊆ S) (hd : Disjoint A B) (r : ℕ) :
    mass S r (A ∪ B) * (S.card.choose r : ℝ) ≤ mass S r A * mass S r B := by
  have hh := card_le_card (union_subset h g)
  rw [card_union_of_disjoint hd] at hh
  unfold mass
  rw [card_union_of_disjoint hd, ← Nat.sub_sub]
  exact_mod_cast choose_corr (k := r) (m := S.card-A.card) (n := S.card) (b := B.card)
    (by omega) (by omega)

lemma covariance (hr : r ≤ S.card) (h : A ⊆ S) (g : B ⊆ S) :
    ∑ Y ∈ S.powersetCard r, (miss A Y - avg S r A) * (miss B Y - avg S r B) =
      mass S r (A ∪ B) - mass S r A * mass S r B / (S.card.choose r : ℝ) := by
  have hn : (0:ℝ) < S.card.choose r := by exact_mod_cast Nat.choose_pos hr
  simp only [sub_mul,mul_sub,miss_both,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,card_powersetCard,miss_count h,miss_count g,miss_count (union_subset h g),
    nsmul_eq_mul,avg]
  field_simp
  ring

lemma diagonal (hr : r ≤ S.card) (h : A ⊆ S) :
    ∑ Y ∈ S.powersetCard r, (miss A Y - avg S r A) * (miss A Y - avg S r A) ≤
      (S.card.choose r : ℝ) * (1 - avg S r A) := by
  have hn : (0:ℝ) < S.card.choose r := by exact_mod_cast Nat.choose_pos hr
  have hm : 2*mass S r A - S.card.choose r ≤ mass S r A * mass S r A / (S.card.choose r : ℝ) :=
    (le_div_iff₀ hn).mpr (by nlinarith [sq_nonneg (mass S r A - S.card.choose r)])
  rw [covariance hr h h, union_idempotent, avg,mul_sub,mul_one,mul_div_cancel₀ _ hn.ne']
  linarith

theorem variance (hr : r ≤ S.card) (hF : ∀ i ∈ I, F i ⊆ S)
    (hD : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (F i) (F j)) :
    ∑ Y ∈ S.powersetCard r, (emptyCount I F Y - center S r I F)^2 ≤
      (S.card.choose r : ℝ) * (I.card - center S r I F) := by
  let d := fun (i : ℕ) (Y : Finset ℕ) => miss (F i) Y - avg S r (F i)
  have eq (Y : Finset ℕ) : (emptyCount I F Y - center S r I F)^2 =
      ∑ i ∈ I, ∑ j ∈ I, d i Y * d j Y := by
    rw [emptyCount, center, ← sum_sub_distrib, sq, sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_sum]
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ I, (S.card.choose r : ℝ) * (1 - avg S r (F i)) := by
      apply sum_le_sum
      intro i hi
      rw [sum_comm]
      calc
        _ ≤ ∑ j ∈ I, if i = j then (S.card.choose r : ℝ) * (1 - avg S r (F i)) else 0 := by
          apply sum_le_sum
          intro j hj
          split
          · rename_i e
            subst j; exact diagonal hr (hF i hi)
          · rename_i he
            unfold d
            rw [covariance hr (hF i hi) (hF j hj)]
            have hn : (0:ℝ) < S.card.choose r := by exact_mod_cast Nat.choose_pos hr
            exact sub_nonpos.mpr ((le_div_iff₀ hn).mpr
              (mass_corr (hF i hi) (hF j hj) (hD i hi j hj he) r))
        _ = _ := by simp [hi]
    _ = _ := by rw [← mul_sum,sum_sub_distrib]; simp [center]

end DV

def anchored (M u : ℕ) := (U M).filter fun Y => u ∈ Y
variable {M u : ℕ}

lemma insert_inj (M u : ℕ) :
    Set.InjOn (fun Y => insert u Y) (↑(((G M).erase u).powersetCard (k M - 1)) : Set (Finset ℕ)) := by
  have he (Y : Finset ℕ) (hy : Y ∈ ((G M).erase u).powersetCard (k M - 1)) : u ∉ Y :=
    fun h => notMem_erase u (G M) ((mem_powersetCard.mp hy).1 h)
  intro Y hY Z hZ eq
  have hf := congrArg (fun X : Finset ℕ => X.erase u) eq
  simpa only [erase_insert (he Y hY),erase_insert (he Z hZ)] using hf

lemma anchored_image (hu : u ∈ G M) (hk : 1 ≤ k M) :
    anchored M u = (((G M).erase u).powersetCard (k M - 1)).image (fun Y => insert u Y) := by
  ext Y
  constructor
  · intro hY
    obtain ⟨hm,hh⟩ := mem_filter.mp hY
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hm
    exact mem_image.mpr ⟨Y.erase u,mem_powersetCard.mpr
      ⟨erase_subset_erase _ hs,by rw [card_erase_of_mem hh,hc]⟩,insert_erase hh⟩
  intro hY
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hY
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hX
  have he : u ∉ X := fun h => notMem_erase u (G M) (hs h)
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hu (hs.trans (erase_subset ..)),
    by rw [card_insert_of_notMem he,hc];omega⟩,mem_insert_self ..⟩

def A (M : ℕ) := Nat.choose (H M - 1) (k M - 1)

theorem Hsplit (hM : 1 ≤ M) : H M = 2^(M-1)*2 := by
  rw [← pow_succ,Nat.sub_add_cancel hM]
  rfl

theorem kbig (hM : 1 ≤ M) : 2 ≤ k M := by
  have h : M ≤ 2^(M-1) := by
    have ht := Nat.lt_two_pow_self (n := M-1)
    omega
  rw [k,Nat.le_div_iff_mul_le hM,Hsplit hM,mul_comm]
  exact Nat.mul_le_mul_right _ h

theorem identity (hM : 1 ≤ M) : H M*A M = (U M).card*k M := by
  have hH : 1 ≤ H M := (by unfold H;positivity : 0 < H M)
  have hk := kbig hM
  have hh := Nat.add_one_mul_choose_eq (H M-1) (k M-1)
  rw [Nat.sub_add_cancel hH,Nat.sub_add_cancel (show 1 ≤ k M by omega)] at hh
  rw [U,card_powersetCard,G,card_range]
  exact hh

end Block
end

noncomputable section
namespace Block
open Finset
open scoped Classical


open DV
variable {M l x : ℕ}

def mu (M : ℕ) : ℝ :=
  ∑ i ∈ range M, ((H M - 1 - i).choose (k M - 1) : ℝ) / (A M : ℝ)

lemma mu_nonneg (M : ℕ) : 0 ≤ mu M := by
  exact sum_nonneg fun _ _ => by positivity

def loss (M l : ℕ) (Y : Finset ℕ) : ℝ :=
  ∑ x ∈ Y, |score M l Y x - mu M|

lemma loss_nonneg (M l : ℕ) (Y : Finset ℕ) : 0 ≤ loss M l Y :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma center_eq (hl : Legal M l) (hx : x ∈ G M) :
    center ((G M).erase x) (k M-1) (range M) (rivals M l x) = mu M := by
  refine sum_congr rfl ?_
  intro i hi
  rw [avg,mass,card_erase_of_mem hx,rivals_card hl hx (mem_range.mp hi)]
  simp only [G,card_range,A]

lemma insert_score (hl : Legal M l) (x : ℕ) (Y : Finset ℕ) :
    score M l (insert x Y) x = emptyCount (range M) (rivals M l x) Y := by
  refine sum_congr rfl ?_
  intro i _
  have hm : x ∉ rivals M l x i :=
    fun h => notMem_erase _ _ (rivals_sub hl.pos M x i h)
  simp [miss, Finset.disjoint_insert_left, hm]

theorem anchor_var (hM : 1 ≤ M) (hl : Legal M l) (hx : x ∈ G M) :
    ∑ Y ∈ anchored M x, (score M l Y x - mu M)^2 ≤ (A M:ℝ)*M := by
  have hr : k M - 1 ≤ ((G M).erase x).card := by
    rw [card_erase_of_mem hx,G,card_range]
    exact Nat.sub_le_sub_right (Nat.div_le_self _ _) _
  have hv := variance (F := rivals M l x) (I := range M) hr
    (fun i _ => rivals_sub hl.pos M x i) (fun _ _ _ _ => rivals_disjoint hl.pos M x)
  rw [center_eq hl hx,card_range,card_erase_of_mem hx] at hv
  rw [anchored_image hx (le_trans (by decide : 1 ≤ 2) (kbig hM)),sum_image (insert_inj M x)]
  simp_rw [insert_score hl]
  refine hv.trans ?_
  simp only [G,card_range,A]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (mu_nonneg M)) (by positivity)

theorem anchor_abs (hM : 1 ≤ M) (hl : Legal M l) (hx : x ∈ G M)
    {t : ℝ} (ht : 0 < t) (hp : (M:ℝ) ≤ t^2) :
    ∑ Y ∈ anchored M x, |score M l Y x - mu M| ≤ (A M:ℝ)*t := by
  have hn : (anchored M x).card = A M := by
    rw [anchored_image hx (le_trans (by decide : 1 ≤ 2) (kbig hM)),
      card_image_of_injOn (insert_inj M x), card_powersetCard, card_erase_of_mem hx, G, card_range]
    rfl
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ Y ∈ anchored M x, ((score M l Y x - mu M)^2 + t^2) := by
      apply sum_le_sum
      intro Y _
      have aux (z : ℝ) : 2*t*|z| ≤ z^2 + t^2 := by
        nlinarith [sq_nonneg (|z|-t),sq_abs z]
      exact aux _
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,hn]
      nlinarith [anchor_var hM hl hx, mul_le_mul_of_nonneg_left hp
        (show (0:ℝ) ≤ A M by positivity)]

theorem total_loss (hM : 1 ≤ M) (hl : Legal M l) {δ : ℝ} (hd : 0 < δ)
    (hp : (M:ℝ) ≤ (δ*M)^2) :
    ∑ Y ∈ U M, loss M l Y ≤ (U M).card * (δ * H M) := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have he (Y : Finset ℕ) (hy : Y ∈ U M) :
      Y = (G M).filter fun x => x ∈ Y := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨(mem_powersetCard.mp hy).1 h,h⟩,And.right⟩
  calc
    _ = ∑ Y ∈ U M, ∑ x ∈ G M, if x ∈ Y then |score M l Y x - mu M| else 0 := by
      refine sum_congr rfl ?_
      intro Y hY
      rw [← sum_filter, ← he Y hY]
      rfl
    _ = ∑ x ∈ G M, ∑ Y ∈ anchored M x, |score M l Y x - mu M| := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => (sum_filter ..).symm
    _ ≤ ∑ _x ∈ G M, (A M:ℝ)*(δ*M) :=
      sum_le_sum fun _ hx => anchor_abs hM hl hx (by positivity) hp
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,G,card_range,← mul_assoc,← Nat.cast_mul,identity hM,Nat.cast_mul]
      calc
        _ = ((U M).card:ℝ)*(δ*((k M:ℝ)*M)) := by ring
        _ ≤ _ := by
          have hk : (k M:ℝ)*M ≤ H M := by exact_mod_cast Nat.div_mul_le_self (H M) M
          gcongr

end Block
end

noncomputable section
namespace Block
open Finset
open scoped Classical

variable {M l x v i j y : ℕ} {Y X : Finset ℕ}

def won (M l : ℕ) (Y : Finset ℕ) (x : ℕ) :=
  ((range M).filter fun i => Disjoint Y (rivals M l x i)).image (jump l x)

def billed (M l : ℕ) (Y X : Finset ℕ) :=
  X.biUnion (won M l Y)

lemma mem_won :
    y ∈ won M l Y x ↔ ∃ i < M, Disjoint Y (rivals M l x i) ∧ jump l x i = y := by
  simp only [won, mem_image, mem_filter, mem_range, and_assoc]

lemma won_card (hl : Legal M l) (Y : Finset ℕ) (x : ℕ) :
    ((won M l Y x).card:ℝ) = score M l Y x := by
  rw [won,card_image_of_injOn (shift_inj hl.pos x).injOn,score,← sum_filter]
  simp

lemma won_disjoint (hY : Y ⊆ G M) (hx : x ∈ Y) (hv : v ∈ Y) (hne : x ≠ v) :
    Disjoint (won M l Y x) (won M l Y v) := by
  refine disjoint_left.mpr ?_
  intro y hy hz
  obtain ⟨i,_,hi,ei⟩ := mem_won.mp hy
  obtain ⟨j,_,hj,ej⟩ := mem_won.mp hz
  rcases lt_trichotomy i j with h|h|h
  · exact disjoint_left.mp hj hx (mem_filter.mpr ⟨hY hx,i,h,ei.trans ej.symm⟩)
  · subst j
    exact hne (jump_inj l i (ei.trans ej.symm))
  · exact disjoint_left.mp hi hv (mem_filter.mpr ⟨hY hv,j,h,ej.trans ei.symm⟩)

theorem billed_card (hl : Legal M l) (hY : Y ⊆ G M) (hX : X ⊆ Y) :
    ((billed M l Y X).card:ℝ) = ∑ x ∈ X, score M l Y x := by
  have hd : (X : Set ℕ).PairwiseDisjoint (won M l Y) :=
    fun _ hx _ hv hne => won_disjoint hY (hX hx) (hX hv) hne
  rw [billed,card_biUnion hd,Nat.cast_sum]
  exact sum_congr rfl fun x _ => won_card hl Y x

lemma billed_sub (M l : ℕ) (Y X : Finset ℕ) :
    billed M l Y X ⊆ targets M l X := by
  intro y hy
  obtain ⟨x,hx,hw⟩ := mem_biUnion.mp hy
  obtain ⟨i,hi,_,he⟩ := mem_won.mp hw
  exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨i,mem_range.mpr hi,he⟩⟩

lemma first_source (hx : x ∈ Y) (hi : i < M) (he : jump l x i = y) :
    ∃ v ∈ Y, ∃ j ≤ i, jump l v j = y ∧ y ∈ won M l Y v := by
  have hu : ∃ j, ∃ v ∈ Y, jump l v j = y := ⟨i,x,hx,he⟩
  obtain ⟨v,hv,heq⟩ := Nat.find_spec hu
  have hle : Nat.find hu ≤ i := Nat.find_min' hu ⟨x,hx,he⟩
  refine ⟨v,hv,Nat.find hu,hle,heq,mem_won.mpr
    ⟨Nat.find hu,hle.trans_lt hi,disjoint_left.mpr ?_,heq⟩⟩
  intro w hw hr
  obtain ⟨_,a,ha,ea⟩ := mem_filter.mp hr
  exact Nat.find_min hu ha ⟨w,hw,ea.trans heq⟩

def need (M : ℕ) := (9*k M+19)/20
def below (Y : Finset ℕ) (t : ℕ) := Y.filter fun x => x < t

lemma prefix_exists (hY : Y ∈ U M) : ∃ t, (below Y t).card = need M := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hY
  have hy : below Y (H M) = Y := filter_true_of_mem fun x hx => mem_range.mp (hs hx)
  have hu : ∃ t, need M ≤ (below Y t).card := by
    refine ⟨H M,?_⟩
    rw [hy,hc,need]
    omega
  refine ⟨Nat.find hu,le_antisymm ?_ (Nat.find_spec hu)⟩
  generalize hn : Nat.find hu = t
  cases t with
  | zero => simp [below]
  | succ t =>
    have ht := Nat.find_min hu (show t < Nat.find hu by omega)
    have hsub : below Y (t+1) ⊆ insert t (below Y t) := by
      intro x hx
      obtain ⟨hy',hl⟩ := mem_filter.mp hx
      by_cases he : x = t
      · simp [he]
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hy',by omega⟩)
    have := (card_le_card hsub).trans (card_insert_le ..)
    omega

end Block
end

noncomputable section
namespace Block
open Finset
open scoped Classical


variable {M b l x v i j y t q : ℕ} {Y : Finset ℕ}

def fringe (t w : ℕ) := range w ∪ Ico (t-w) (t+w)

lemma fringe_le (t w : ℕ) : (fringe t w).card ≤ 3*w := by
  unfold fringe
  refine (card_union_le ..).trans ?_
  rw [card_range,Nat.card_Ico]
  omega

lemma jump_le (l x i : ℕ) : jump l x i ≤ x+2^i := by
  let u := width l i
  change x/u*u+(x+2^i) % u ≤ x+2^i
  rw [← Nat.mod_add_mod, Nat.mul_comm (x/u)]
  exact (Nat.add_le_add_left (Nat.mod_le _ _) _).trans
    (by rw [← Nat.add_assoc,Nat.div_add_mod])

lemma wrap (hv : v ∈ G M) (hj : j < M) (hy : jump M v j < v) :
    jump M v j < 2^j := by
  have hv' : v < H M := mem_range.mp hv
  have eq : jump M v j = (v+2^j) % H M := by
    simp [jump, Nat.div_eq_of_lt hj, H, Nat.div_eq_of_lt (show v < 2^M from hv')]
  rw [eq] at hy ⊢
  have hh : H M ≤ v+2^j := by
    by_contra! h
    rw [Nat.mod_eq_of_lt h] at hy
    exact (Nat.not_lt.mpr (Nat.le_add_right v _)) hy
  rw [Nat.mod_eq_sub_mod hh]
  exact (Nat.mod_le _ _).trans_lt (by omega)

lemma crosses (hmode : l = b ∨ l = M) (hv : v ∈ G M)
    (hv' : t ≤ v) (hx : x < t) (hi : i < M-q-b)
    (hj : j ≤ i) (ex : jump l x i = y) (ev : jump l v j = y) :
    y ∈ fringe t (2^(M-q)) := by
  let w := 2^(M-q)
  have hpow : 2^i ≤ w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hyt : y < t+w := by have := jump_le l x i; omega
  rw [fringe,mem_union,mem_range,mem_Ico]
  change y < w ∨ t-w ≤ y ∧ y < t+w
  by_cases h : t ≤ y
  · exact Or.inr ⟨by omega,hyt⟩
  rcases hmode with rfl|rfl
  · have hw : width l j ≤ w := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      rw [Nat.add_mul,one_mul]
      have := Nat.div_mul_le_self j l
      omega
    have he : v/width l j*width l j ≤ y := by
      rw [← ev]
      exact Nat.le_add_right _ _
    have := Nat.lt_div_mul_add (a := v) (width_pos l j)
    exact Or.inr ⟨by omega,hyt⟩
  · have hh := wrap hv (show j < l by omega) (by omega)
    exact Or.inl (ev ▸ hh.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans hpow))

def lastTargets (M l b q : ℕ) (Y : Finset ℕ) :=
  Y.biUnion fun x => (Ico (M-q-b) M).image (jump l x)

lemma last_le (hY : Y ∈ U M) (l b q : ℕ) :
    (lastTargets M l b q Y).card ≤ k M * (q+b) := by
  calc
    _ ≤ ∑ _x ∈ Y, (q+b) := by
      apply card_biUnion_le.trans
      apply sum_le_sum
      intro x _
      refine card_image_le.trans ?_
      rw [Nat.card_Ico]
      omega
    _ = _ := by rw [sum_const,smul_eq_mul,(mem_powersetCard.mp hY).2]

theorem prefix_sub (hmode : l = b ∨ l = M) (hY : Y ⊆ G M) (t q : ℕ) :
    targets M l (below Y t) ⊆
      billed M l Y (below Y t) ∪ lastTargets M l b q Y ∪ fringe t (2^(M-q)) := by
  intro z hz
  obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
  obtain ⟨i,hi,he⟩ := mem_image.mp hz
  obtain ⟨hx',hxt⟩ := mem_filter.mp hx
  have hi' := mem_range.mp hi
  simp only [mem_union]
  by_cases h : i < M-q-b
  · obtain ⟨v,hv,j,hj,ev,hw⟩ := first_source hx' hi' he
    by_cases hvt : v < t
    · exact Or.inl (Or.inl (mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨hv,hvt⟩,hw⟩))
    · exact Or.inr (crosses hmode (hY hv) (by omega) hxt h hj he ev)
  · exact Or.inl (Or.inr (mem_biUnion.mpr
      ⟨x,hx',mem_image.mpr ⟨i,mem_Ico.mpr ⟨by omega,hi'⟩,he⟩⟩))

lemma prefix_card (hmode : l = b ∨ l = M) (hY : Y ∈ U M) (t q : ℕ) :
    (targets M l (below Y t)).card ≤
      (billed M l Y (below Y t)).card + k M*(q+b) + 3*2^(M-q) := by
  have h := card_le_card (prefix_sub hmode (mem_powersetCard.mp hY).1 t q)
  exact h.trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left (last_le hY l b q) _))
      (fringe_le ..)))

end Block
end

noncomputable section
namespace Block
open Finset
open scoped Classical


variable {M l b : ℕ} {Y X : Finset ℕ}

lemma sum_compare (M l : ℕ) (hX : X ⊆ Y) :
    |(∑ x ∈ X, score M l Y x) - X.card * mu M| ≤ loss M l Y := by
  rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans
    (sum_le_sum_of_subset_of_nonneg hX fun _ _ _ => abs_nonneg _)

theorem low_bound (hl : Legal M l) (hY : Y ∈ U M) :
    (need M : ℝ)*mu M ≤ best M l Y + loss M l Y := by
  have hcard := (mem_powersetCard.mp hY).2
  have hs : {z : ℕ | ∃ X ⊆ Y, 9*k M ≤ 20*X.card ∧ z = (targets M l X).card}.Nonempty :=
    ⟨_,Y,Subset.rfl,by omega,rfl⟩
  obtain ⟨X,hX,hc,he⟩ := Nat.sInf_mem hs
  change best M l Y = (targets M l X).card at he
  have hn : (need M:ℝ) ≤ X.card := by
    exact_mod_cast (show need M ≤ X.card by unfold need; omega)
  have h := (abs_le.mp (sum_compare M l hX)).1
  rw [← billed_card hl (mem_powersetCard.mp hY).1 hX] at h
  have hk : ((billed M l Y X).card:ℝ) ≤ (targets M l X).card :=
    by exact_mod_cast card_le_card (billed_sub M l Y X)
  rw [he]
  exact (mul_le_mul_of_nonneg_right hn (mu_nonneg M)).trans (by linarith)

def rim (M b q : ℕ) : ℝ :=
  (k M:ℝ)*(q+(b:ℝ)) + 3*(2:ℝ)^(M-q)

theorem high_bound (hl : Legal M l) (hmode : l = b ∨ l = M) (hY : Y ∈ U M) (q : ℕ) :
    (best M l Y:ℝ) ≤ need M * mu M + loss M l Y + rim M b q := by
  obtain ⟨t,ht⟩ := prefix_exists hY
  have hX : below Y t ⊆ Y := filter_subset ..
  have hk : best M l Y ≤ (targets M l (below Y t)).card := by
    apply Nat.sInf_le
    exact ⟨_,hX,by rw [ht,need];omega,rfl⟩
  have h : (best M l Y:ℝ) ≤ ((billed M l Y (below Y t)).card:ℝ) + rim M b q := by
    unfold rim
    rw [← add_assoc]
    exact_mod_cast hk.trans (prefix_card hmode hY t q)
  rw [billed_card hl (mem_powersetCard.mp hY).1 hX] at h
  have hm := (abs_le.mp (sum_compare M l hX)).2
  rw [ht] at hm
  linarith

theorem difference (hb : Legal M b) (hM : 1 ≤ M) (hY : Y ∈ U M) (q : ℕ) :
    (Nat.dist (best M b Y) (best M M Y):ℝ) ≤ loss M b Y + loss M M Y + rim M b q := by
  have hL : Legal M M := ⟨hM,dvd_refl _⟩
  have h₁ := low_bound hb hY
  have h₂ := low_bound hL hY
  have h₃ := high_bound hb (Or.inl rfl) hY q
  have h₄ := high_bound hL (Or.inr rfl : M = b ∨ M = M) hY q
  rcases le_total (best M b Y) (best M M Y) with h|h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]
    linarith
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
    linarith

end Block
end

noncomputable section
namespace Block
open Finset
open scoped Classical


variable {M b q : ℕ} {δ : ℝ}

theorem rim_le (hd : 0 < δ) (hq : q ≤ M) (ht : 3 ≤ δ*(2:ℝ)^q)
    (hk : (q:ℝ)+b ≤ δ*M) : rim M b q ≤ 2*(δ*H M) := by
  have h₁ : (k M:ℝ)*(q+(b:ℝ)) ≤ δ*H M := calc
    _ ≤ (k M:ℝ)*(δ*M) := by gcongr
    _ = δ*((k M:ℝ)*M) := by ring
    _ ≤ _ := by
      have : (k M:ℝ)*M ≤ H M := by exact_mod_cast Nat.div_mul_le_self (H M) M
      gcongr
  have h₂ : 3*(2:ℝ)^(M-q) ≤ δ*H M := calc
    _ ≤ δ*(2:ℝ)^q*2^(M-q) := by gcongr
    _ = _ := by
      rw [mul_assoc,← pow_add,Nat.add_sub_of_le hq,H]
      push_cast
      rfl
  unfold rim
  linarith

theorem mean_diff (hM : 1 ≤ M) (hb : Legal M b) (hd : 0 < δ)
    (hp : (M:ℝ) ≤ (δ*M)^2) (hr : rim M b q ≤ 2*(δ*H M)) :
    ∑ Y ∈ U M, (Nat.dist (best M b Y) (best M M Y) : ℝ) ≤
      (U M).card * (4*(δ*H M)) := by
  calc
    _ ≤ ∑ Y ∈ U M, (loss M b Y + loss M M Y + rim M b q) :=
      sum_le_sum fun _ hy => difference hb hM hy q
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
      linarith [total_loss hM hb hd hp, total_loss hM (show Legal M M from ⟨hM,dvd_refl _⟩) hd hp,
        mul_le_mul_of_nonneg_left hr (show 0 ≤ ((U M).card:ℝ) by positivity)]

theorem parameters (b : ℕ) (hd : 0 < δ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M ≥ m₀, (M:ℝ) ≤ (δ*M)^2 ∧
      ∃ q, rim M b q ≤ 2*(δ*H M) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (3/δ)
  have ht : 3 ≤ δ*(2:ℝ)^q := by
    rw [mul_comm,← div_le_iff₀ hd]
    exact hq.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=q)).le)
  obtain ⟨u,hu⟩ := exists_nat_gt (1/δ^2)
  obtain ⟨v,hv⟩ := exists_nat_gt (((q:ℝ)+b)/δ)
  refine ⟨q+u+v+1,by omega,?_⟩
  intro M hM
  constructor
  · have ht' : 1 ≤ (M:ℝ)*δ^2 :=
      (div_le_iff₀ (by positivity : 0 < δ^2)).mp
        (hu.le.trans (by exact_mod_cast (show u ≤ M by omega)))
    nlinarith [mul_le_mul_of_nonneg_right ht' (show (0:ℝ) ≤ M by positivity)]
  · refine ⟨q,rim_le hd (by omega) ht ?_⟩
    rw [mul_comm δ]
    exact (div_le_iff₀ hd).mp (hv.le.trans (by exact_mod_cast (show v ≤ M by omega)))

def bad (M b : ℕ) (ε : ℝ) :=
  (U M).filter fun Y => ε*H M < (b:ℝ)*Nat.dist (best M b Y) (best M M Y)

theorem limit (b : ℕ) (hb : 1 ≤ b) (ε η : ℝ) (he : 0 < ε) (hn : 0 < η) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M ≥ m₀, b ∣ M → ((bad M b ε).card:ℝ) < η*(U M).card := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  let d := ε*η/(8*b)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨m₀,hm,hp⟩ := parameters b hd
  refine ⟨m₀,hm,?_⟩
  intro M hM hdiv
  obtain ⟨h₁,q,h₂⟩ := hp M hM
  have h := mean_diff (hm.trans hM) (show Legal M b from ⟨hb,hdiv⟩) hd h₁ h₂
  have hH : 0 < (H M:ℝ) := by unfold H; positivity
  have hU : 0 < ((U M).card:ℝ) := by
    rw [U,card_powersetCard,G,card_range]
    exact_mod_cast Nat.choose_pos (show k M ≤ H M from Nat.div_le_self _ _)
  let D (Y : Finset ℕ) := (Nat.dist (best M b Y) (best M M Y):ℝ)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ ε*H M by positivity)
  calc
    _ = ∑ _Y ∈ bad M b ε, ε*H M := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ Y ∈ bad M b ε, b*D Y := sum_le_sum fun _ hy => (mem_filter.mp hy).2.le
    _ ≤ ∑ Y ∈ U M, b*D Y := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by unfold D;positivity
    _ ≤ (b:ℝ)*((U M).card * (4*(d*H M))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left h hb'.le
    _ = η*(U M).card * (ε*H M)/2 := by
      unfold d
      field_simp
      ring
    _ < _ := half_lt_self (by positivity)

end Block
end

theorem Conjectures.TriangleLogSaving.Wmf1 : (open scoped Classical in
∀ ε η : ℝ, 0 < ε → 0 < η → ∃ B : ℕ, 1 ≤ B ∧ ∀ b ≥ B,
∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M : ℕ, m₀ ≤ M →
b ∣ M →
let H : ℕ := 2^M
let G := Finset.range H
let k := H/M
let U := G.powersetCard k
let add := fun l x i : ℕ =>
 let u := 2^((i/l+1)*l)
 x/u*u + (x+2^i) % u
let size := fun (l : ℕ) (X : Finset ℕ) => (X.biUnion fun x => (Finset.range M).image (add l x)).card
let best := fun (l : ℕ) (Y : Finset ℕ) =>
 sInf {z : ℕ | ∃ X ⊆ Y, 9*k ≤ 20*X.card ∧ z = size l X}
let bad := U.filter fun Y => ε*H < (b:ℝ)*Nat.dist (best b Y) (best M Y)
(bad.card:ℝ) < η*U.card) := by
  intro ε η he hn
  exact ⟨1, le_rfl, fun b hb => Block.limit b hb ε η he hn⟩
