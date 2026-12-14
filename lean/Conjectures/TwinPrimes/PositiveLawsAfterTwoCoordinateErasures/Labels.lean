import Conjectures.TwinPrimes.PositiveLawsAfterTwoCoordinateErasures.Projection

namespace Erased
open Finset
noncomputable section
open scoped Classical

variable {m : ℕ} {q : Fin m → ℕ}
abbrev Edge (m : ℕ) := {e : Fin m × Fin m // e.1 ≤ e.2}
abbrev Bits (m : ℕ) := Edge m → ZMod 2
abbrev Board (m : ℕ) := Fin m → Bits m

def ed (i j : Fin m) : Edge m := ⟨(min i j,max i j), min_le_max⟩
def ends (e : Edge m) := ({e.val.1,e.val.2} : Finset (Fin m))
def col (e : Edge m) := e.val.1 + e.val.2
def known (S : Finset (Fin m)) := (univ : Finset (Edge m)).filter fun e => S ⊆ ends e

theorem ends_ed (i j : Fin m) : ends (ed i j) = {i,j} := by
  rcases le_total i j with h|h
  · simp [ends,ed,min_eq_left h,max_eq_right h]
  · simp [ends,ed,min_eq_right h,max_eq_left h,pair_comm]

theorem col_ed (i j : Fin m) : col (ed i j) = i+j := by
  rcases le_total i j with h|h
  · simp [col,ed,min_eq_left h,max_eq_right h]
  · simp [col,ed,min_eq_right h,max_eq_left h,add_comm]

theorem ed_inj (i : Fin m) : Function.Injective (ed i) := by
  have : NeZero m := ⟨by have := i.isLt; omega⟩
  intro j k h
  exact add_left_cancel (show i+j = i+k by rw [← col_ed,← col_ed,h])

theorem star (i : Fin m) :
    known {i} = (univ : Finset (Fin m)).image (ed i) := by
  ext e
  simp only [known,mem_filter,mem_univ,true_and,singleton_subset_iff,mem_image]
  constructor
  · intro he
    rcases e with ⟨⟨l,r⟩,h⟩
    change l ≤ r at h
    change i ∈ ({l,r} : Finset (Fin m)) at he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact ⟨r,by apply Subtype.ext; simp [ed,min_eq_left h,max_eq_right h]⟩
    · exact ⟨l,by apply Subtype.ext; simp [ed,min_eq_right h,max_eq_left h]⟩
  · rintro ⟨j,rfl⟩
    simp [ends_ed]

theorem pair_known {i j : Fin m} (h : i ≠ j) : known {i,j} = {ed i j} := by
  ext e
  simp only [known,mem_filter,mem_univ,true_and,insert_subset_iff,singleton_subset_iff,
    mem_singleton]
  constructor
  · rintro ⟨hi,hj⟩
    have he : e ∈ known {i} := by simp [known,hi]
    rw [star] at he
    obtain ⟨k,_,rfl⟩ := mem_image.mp he
    rw [ends_ed,mem_insert,mem_singleton] at hj
    rw [hj.resolve_left h.symm]
  · rintro rfl
    simp [ends_ed]

theorem no_known {S : Finset (Fin m)} (h : 3 ≤ S.card) : known S = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  have le := card_le_card (mem_filter.mp he).2
  have : (ends e).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  omega

def label (x : Board m) (e : Edge m) : ZMod 2 :=
  ∑ i, if i ∈ ends e then 0 else x i e

def patch (S : Finset (Fin m)) (x y : Board m) : Board m :=
  fun i => if i ∈ S then y i else x i

theorem label_keep {S : Finset (Fin m)} {e : Edge m} (he : e ∈ known S) (x y : Board m) :
    label (patch S x y) e = label x e := by
  have h := (mem_filter.mp he).2
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp [h hi]
  · simp [patch,hi]

def lift (S : Finset (Fin m)) (t : Bits m) : Board m := fun i e =>
  if h : ∃ j ∈ S, j ∉ ends e then (if i = h.choose then t e else 0) else 0

theorem label_move (S : Finset (Fin m)) (x y : Board m) (t : Bits m) (e : Edge m) :
    label (patch S x (y + lift S t)) e =
      if e ∈ known S then label x e else label (patch S x y) e + t e := by
  by_cases he : e ∈ known S
  · rw [ite_eq_left he,label_keep he]
  rw [ite_eq_right he]
  have w : ∃ j ∈ S, j ∉ ends e :=
    not_subset.mp (fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩))
  obtain ⟨hi,hn⟩ := w.choose_spec
  unfold label
  have ht : (∑ i : Fin m, if i = w.choose then t e else 0) = t e := by simp
  rw [← ht,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i = w.choose
  · subst i
    simp [patch,hi,hn,lift,w]
  · by_cases hs : i ∈ S <;> simp [patch,hs,lift,w,h]

def hit (z b : Bits m) : ℝ := if z = b then 1 else 0

def agrees (S : Finset (Fin m)) (x : Board m) (b : Bits m) :=
  ∀ e ∈ known S, label x e = b e

theorem hit_prod (z b : Bits m) :
    hit z b = ∏ e, (if z e = b e then (1:ℝ) else 0) := by
  by_cases he : z = b
  · simp [hit,he]
  obtain ⟨e,ne⟩ := Function.ne_iff.mp he
  rw [prod_eq_zero (mem_univ e) (by simp [ne])]
  simp [hit,he]

theorem average_bits (S : Finset (Fin m)) (x y : Board m) (b : Bits m) :
    (∑ t : Bits m, hit (label (patch S x (y + lift S t))) b) =
    if agrees S x b then (2:ℝ)^(known S).card else 0 := by
  let term := fun (e : Edge m) (a : ZMod 2) =>
    if (if e ∈ known S then label x e else label (patch S x y) e + a) = b e then (1:ℝ) else 0
  have hprod : (∑ t : Bits m, hit (label (patch S x (y + lift S t))) b) =
      ∏ e, ∑ a, term e a := by
    rw [Fintype.prod_sum (κ := fun _ : Edge m => ZMod 2) term]
    apply sum_congr rfl
    intro t _
    rw [hit_prod]
    apply prod_congr rfl
    intro e _
    rw [label_move]
  rw [hprod]
  split
  · next ha =>
      have val (e : Edge m) : (∑ a, term e a) = if e ∈ known S then 2 else 1 := by
        by_cases he : e ∈ known S
        · simp [term,he,ha e he,ZMod.card]
        simp only [term,he,ite_false,← eq_sub_iff_add_eq']
        simp
      simp_rw [val]
      rw [← prod_filter]
      simp
  · next ha =>
      unfold agrees at ha
      push Not at ha
      obtain ⟨e,he,hn⟩ := ha
      exact prod_eq_zero (mem_univ e) (by simp [term,he,hn])

theorem average_board (S : Finset (Fin m)) (x : Board m) (b : Bits m) :
    (∑ y : Board m, hit (label (patch S x y)) b) * (Fintype.card (Bits m):ℝ) =
      (Fintype.card (Board m):ℝ) * (if agrees S x b then (2:ℝ)^(known S).card else 0) := by
  calc
    _ = ∑ t : Bits m, ∑ y : Board m, hit (label (patch S x (y+lift S t))) b := by
      rw [mul_comm]
      have eq (t : Bits m) :
          (∑ y : Board m, hit (label (patch S x (y+lift S t))) b) =
            (∑ y : Board m, hit (label (patch S x y)) b) :=
        Equiv.sum_comp (Equiv.addRight (lift S t)) (fun y => hit (label (patch S x y)) b)
      simp_rw [eq]
      simp
    _ = _ := by rw [sum_comm]; simp [average_bits]

def sizes (m : ℕ) (_ : Fin m) := Fintype.card (Bits m)
def board (m : ℕ) : Pt (sizes m) ≃ Board m :=
  Equiv.piCongrRight (fun _ : Fin m => (Fintype.equivFin (Bits m)).symm)

def code (w : Fin m → ZMod 2) : Bits m := fun e => w (col e)

theorem code_inj (hm : 3 ≤ m) : Function.Injective (code (m := m)) := by
  have : NeZero m := ⟨by omega⟩
  intro u v h
  funext i
  simpa [code,col_ed] using congrFun h (ed i 0)

def accepted (W : Finset (Fin m → ZMod 2)) : Finset (Pt (sizes m)) :=
  univ.filter fun x => ∃ w ∈ W, label (board m x) = code w

theorem accepted_eq (hm : 3 ≤ m) (W : Finset (Fin m → ZMod 2)) (x : Pt (sizes m)) :
    (if x ∈ accepted W then (1:ℝ) else 0) = ∑ w ∈ W, hit (label (board m x)) (code w) := by
  simp only [accepted,mem_filter,mem_univ,true_and]
  split
  · next hx =>
      obtain ⟨w,hw,h⟩ := hx
      rw [sum_eq_single_of_mem w hw]
      · simp [h,hit]
      · intro v _ hv
        have hne : code w ≠ code v := fun hc => hv ((code_inj hm hc).symm)
        simp [h,hit,hne]
  · next hx =>
      symm
      apply sum_eq_zero
      intro w hw
      have hn : label (board m x) ≠ code w := fun h => hx ⟨w,hw,h⟩
      simp [hit,hn]

def mix (S : Finset (Fin m)) (x y : Pt (sizes m)) : Pt (sizes m) :=
  fun i => if i ∈ S then y i else x i

theorem board_mix (S : Finset (Fin m)) (x y : Pt (sizes m)) :
    board m (mix S x y) = patch S (board m x) (board m y) := by
  funext i
  change (Fintype.equivFin (Bits m)).symm (if i ∈ S then y i else x i) =
    if i ∈ S then (Fintype.equivFin (Bits m)).symm (y i) else (Fintype.equivFin (Bits m)).symm (x i)
  by_cases h : i ∈ S <;> simp only [h, ↓reduceIte]

def count (W : Finset (Fin m → ZMod 2)) (S : Finset (Fin m)) (x : Pt (sizes m)) : ℝ :=
  ((W.filter fun w => agrees S (board m x) (code w)).card : ℝ)

def mass (W : Finset (Fin m → ZMod 2)) (S : Finset (Fin m)) (x : Pt (sizes m)) : ℝ :=
  ∑ y, if mix S x y ∈ accepted W then (1:ℝ) else 0

theorem mass_formula (hm : 3 ≤ m) (W : Finset (Fin m → ZMod 2)) (S : Finset (Fin m))
    (x : Pt (sizes m)) :
    mass W S x * (Fintype.card (Bits m):ℝ) =
    (Fintype.card (Board m):ℝ) * (count W S x * (2:ℝ)^(known S).card) := by
  unfold mass
  simp_rw [accepted_eq hm,board_mix]
  rw [sum_comm,sum_mul]
  calc
    _ = ∑ w ∈ W, (Fintype.card (Board m):ℝ) *
          (if agrees S (board m x) (code w) then (2:ℝ)^(known S).card else 0) := by
        apply sum_congr rfl
        intro w _
        rw [← average_board]
        congr 1
        exact Equiv.sum_comp (board m) (fun y => hit (label (patch S (board m x) y)) (code w))
    _ = _ := by rw [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul]; rfl

theorem mass_none (hm : 3 ≤ m) (W : Finset (Fin m → ZMod 2)) :
    ((accepted W).card:ℝ) * (Fintype.card (Bits m):ℝ) =
      (Fintype.card (Board m):ℝ) * (W.card:ℝ) := by
  let x := (board m).symm 0
  have m1 : mass W univ x = ((accepted W).card:ℝ) := by
    have he (y : Pt (sizes m)) : mix univ x y = y := by funext i; simp [mix]
    simp [mass,he]
  have h0 := no_known (show 3 ≤ (univ : Finset (Fin m)).card by simpa using hm)
  have ck : count W univ x = W.card := by simp [count,agrees,h0]
  simpa only [m1,ck,h0,card_empty,pow_zero,mul_one] using mass_formula hm W univ x

theorem accepted_pos (hm : 3 ≤ m) {W : Finset (Fin m → ZMod 2)} (hw : 0 < (W.card:ℝ)) :
    0 < ((accepted W).card:ℝ) := by
  have hn : 0 < (Fintype.card (Board m):ℝ) := by exact_mod_cast Fintype.card_pos
  apply pos_of_mul_pos_left _ (Nat.cast_nonneg (Fintype.card (Bits m)))
  rw [mass_none hm]
  exact mul_pos hn hw

theorem mass_ratio {a b c n z w : ℝ} (ha : 0 < a) (hb : b ≠ 0) (hw : 0 < w)
    (hx : c*b = n*z) (hy : a*b = n*w) : c/a = z/w := by
  apply (div_eq_div_iff ha.ne' hw.ne').mpr
  apply mul_right_cancel₀ hb
  linear_combination w * hx - z * hy

theorem P_formula (hm : 3 ≤ m) {W : Finset (Fin m → ZMod 2)} (hw : 0 < (W.card:ℝ))
    (S : Finset (Fin m)) (x : Pt (sizes m)) :
    P (accepted W) S x = count W S x * (2:ℝ)^(known S).card / W.card - 1 := by
  let n := ∏ i, sizes m i
  have np : (n:ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < n from prod_pos fun _ _ => Fintype.card_pos).ne'
  have bp : (Fintype.card (Bits m):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ha := accepted_pos hm hw
  have h1 : P (accepted W) S x = mass W S x / (accepted W).card - 1 := by
    unfold P E
    apply congrArg (fun a : ℝ => a-1)
    change (∑ y, if mix S x y ∈ accepted W then (n:ℝ)/(accepted W).card else 0) / (n:ℝ) = _
    have ee : (∑ y, if mix S x y ∈ accepted W then (n:ℝ)/(accepted W).card else 0) =
        mass W S x * ((n:ℝ)/(accepted W).card) := by
      unfold mass
      rw [sum_mul]
      simp
    rw [ee]
    rw [← mul_div_assoc,div_right_comm,mul_div_cancel_right₀ _ np]
  rw [h1,mass_ratio ha bp hw (mass_formula hm W S x) (mass_none hm W)]

theorem single_count (W : Finset (Fin m → ZMod 2)) (i : Fin m) (x : Pt (sizes m)) :
    count W {i} x ≤ 1 := by
  have inst : NeZero m := ⟨by have := i.isLt; omega⟩
  unfold count
  have sub : (W.filter fun w => agrees {i} (board m x) (code w)).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    funext j
    have hk : ed i (j-i) ∈ known {i} := by rw [star]; exact mem_image_of_mem _ (mem_univ _)
    have eq := ((mem_filter.mp hu).2 _ hk).symm.trans ((mem_filter.mp hv).2 _ hk)
    simpa only [code,col_ed,add_sub_cancel] using eq
  exact_mod_cast sub

theorem all_good (hm : 3 ≤ m) {W : Finset (Fin m → ZMod 2)}
    (hw : 0 < (W.card:ℝ)) (half : 2*W.card=2^m) : good (accepted W) := by
  have ha : (accepted W).Nonempty := card_pos.mp (by exact_mod_cast accepted_pos hm hw)
  refine ⟨ha,?_,?_⟩
  · intro S hS x
    have h0 := no_known hS.ge
    rw [P_formula hm hw]
    have h1 : count W S x = W.card := by simp [count,agrees,h0]
    rw [h1,h0,card_empty,pow_zero,mul_one,div_self hw.ne',sub_self]
  · intro i
    have le (x : Pt (sizes m)) : P (accepted W) {i} x ^ 2 ≤ 1 := by
      have hc : (known {i}).card = m := by
        rw [star,card_image_of_injective _ (ed_inj i),card_univ,Fintype.card_fin]
      have hp : (2:ℝ)^m = 2 * (W.card:ℝ) := by exact_mod_cast half.symm
      rw [P_formula hm hw,hc,hp,← mul_assoc,mul_div_cancel_right₀ _ hw.ne']
      have nn : 0 ≤ count W {i} x := Nat.cast_nonneg _
      nlinarith [single_count W i x]
    have hE : E (sizes m) (fun _ => 1) = 1 := by
      unfold E
      have hn : 0 < (∏ i, sizes m i : ℕ) :=
        prod_pos fun _ _ => Fintype.card_pos
      have hc : Fintype.card (Pt (sizes m)) = ∏ i, sizes m i := by simp [Pt,Fintype.card_pi]
      rw [sum_const,card_univ,hc,nsmul_eq_mul,mul_one,div_self (by exact_mod_cast hn.ne')]
    exact le_trans (div_le_div_of_nonneg_right (sum_le_sum fun x _ => le x) (by positivity)) hE.le

theorem pair_score {k : ℕ} (hm : 3 ≤ 2*k+1)
    {W : Finset (Fin (2*k+1) → ZMod 2)} (hw : 0 < (W.card:ℝ))
    (biasW : ∀ (i : Fin (2*k+1)) (b : ZMod 2),
      |2*((W.filter (fun w => w i = b)).card:ℝ)/W.card - 1| = bias k)
    {i j : Fin (2*k+1)} (hij : i ≠ j) :
    dist (accepted W) i j = bias k/2 := by
  have eq (x : Pt (sizes (2*k+1))) : |P (accepted W) {i,j} x| = bias k := by
    have co : count W {i,j} x =
        ((W.filter fun w => w (i+j) = label (board _ x) (ed i j)).card:ℝ) := by
      unfold count
      congr 2
      apply filter_congr
      intro w _
      simp [agrees,pair_known hij,code,col_ed,eq_comm]
    rw [P_formula hm hw,co,pair_known hij,card_singleton,pow_one,mul_comm]
    exact biasW _ _
  unfold dist
  simp_rw [eq]
  have hn : 0 < (∏ l, sizes (2*k+1) l : ℕ) := prod_pos fun _ _ => Fintype.card_pos
  have hc : Fintype.card (Pt (sizes (2*k+1))) = ∏ l, sizes (2*k+1) l := by
    simp [Pt,Fintype.card_pi]
  unfold E
  rw [sum_const,card_univ,hc,nsmul_eq_mul,mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')]

end
end Erased
