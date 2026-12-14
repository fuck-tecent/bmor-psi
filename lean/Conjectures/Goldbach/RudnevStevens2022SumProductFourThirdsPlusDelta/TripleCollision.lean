import Conjectures.Goldbach.RudnevStevens2022SumProductFourThirdsPlusDelta.Incidence
import Conjectures.Goldbach.RudnevStevens2022SumProductFourThirdsPlusDelta.Elimination

namespace RudnevStevens

open Finset
open scoped Pointwise

private theorem sq_card_le_image_mul_collisions {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) (U : Finset β) (hU : (S : Set α).MapsTo f U) :
    S.card ^ 2 ≤ U.card *
      ((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card := by
  classical
  let fiber := fun b : β => S.filter (fun a => f a = b)
  let C := (S ×ˢ S).filter (fun p => f p.1 = f p.2)
  have hf : S.card = ∑ b ∈ U, (fiber b).card :=
    card_eq_sum_card_fiberwise hU
  have hc : (C : Set (α × α)).MapsTo (fun p => f p.1) U := by
    intro p hp
    exact hU (mem_product.mp (mem_filter.mp hp).1).1
  have hc' : C.card = ∑ b ∈ U, (fiber b).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise hc]
    apply sum_congr rfl
    intro b _
    have he : C.filter (fun p => f p.1 = b) = fiber b ×ˢ fiber b := by
      ext p
      simp only [C, fiber, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨h1,h2⟩,he⟩,h⟩
        exact ⟨⟨h1,h⟩,h2,he ▸ h⟩
      · rintro ⟨⟨h1,h⟩,h2,h'⟩
        exact ⟨⟨⟨h1,h2⟩,h.trans h'.symm⟩,h⟩
    rw [he, card_product, sq]
  change S.card ^ 2 ≤ U.card * C.card
  rw [hf,hc']
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) U 1 (fun b => (fiber b).card)

def tripleSums {α : Type*} [Add α] (v : α × α × α) : α × α :=
  (v.1 + v.2.2, v.2.1 + v.2.2)

def differencePairs {α : Type*} [Sub α] [DecidableEq α] (B : Finset α) (t : α) :
    Finset (α × α) :=
  (B ×ˢ B).filter (fun p => p.1 - p.2 = t)

theorem triple_collision_bound {α : Type*} [AddCommGroup α] [DecidableEq α]
    (B : Finset α) (S : Finset (α × α × α)) (hS : S ⊆ B ×ˢ (B ×ˢ B)) :
    ((S ×ˢ S).filter (fun p => tripleSums p.1 = tripleSums p.2)).card ≤
      ∑ t ∈ B - B, (differencePairs B t).card ^ 3 := by
  classical
  let C := (S ×ˢ S).filter (fun p => tripleSums p.1 = tripleSums p.2)
  let diff := fun p : (α × α × α) × (α × α × α) => p.1.1 - p.2.1
  have hd : (C : Set _).MapsTo diff (↑(B-B : Finset α) : Set α) := by
    intro p hp
    have h := mem_product.mp (mem_filter.mp hp).1
    exact sub_mem_sub (mem_product.mp (hS h.1)).1 (mem_product.mp (hS h.2)).1
  change C.card ≤ _
  rw [card_eq_sum_card_fiberwise hd]
  apply sum_le_sum
  intro t _
  let D := differencePairs B t
  have bound : (C.filter (fun p => diff p = t)).card ≤ (D ×ˢ (D ×ˢ D)).card := by
    apply card_le_card_of_injOn (fun p => ((p.1.1,p.2.1),(p.1.2.1,p.2.2.1),(p.2.2.2,p.1.2.2)))
    · rintro ⟨⟨r,s,b⟩,⟨r',s',b'⟩⟩ hp
      obtain ⟨hc, ht⟩ := mem_filter.mp hp
      obtain ⟨hs, he⟩ := mem_filter.mp hc
      obtain ⟨hv, hw⟩ := mem_product.mp hs
      obtain ⟨hr, hs, hb⟩ := (by simpa only [mem_product] using hS hv : r ∈ B ∧ s ∈ B ∧ b ∈ B)
      obtain ⟨hr', hs', hb'⟩ := (by simpa only [mem_product] using hS hw : r' ∈ B ∧ s' ∈ B ∧ b' ∈ B)
      change r - r' = t at ht
      obtain ⟨h1,h2⟩ := (by simpa only [tripleSums, Prod.mk.injEq] using he :
        r + b = r' + b' ∧ s + b = s' + b')
      have h3 : b' - b = t := by
        rw [← ht, sub_eq_sub_iff_add_eq_add]
        simpa only [add_comm] using h1.symm
      have h4 : s - s' = t := by
        rw [← h3, sub_eq_sub_iff_add_eq_add]
        simpa only [add_comm] using h2
      change ((r,r'),(s,s'),(b',b)) ∈ D ×ˢ (D ×ˢ D)
      simp only [D, differencePairs, mem_product, mem_filter]
      exact ⟨⟨⟨hr,hr'⟩, ht⟩,⟨⟨hs,hs'⟩, h4⟩,⟨hb',hb⟩,h3⟩
    · intro p _ q _ he
      simp only [Prod.mk.injEq] at he
      simp only [Prod.ext_iff]
      tauto
  simpa only [card_product, pow_succ, pow_zero, one_mul, mul_assoc] using bound

theorem triple_image_energy_bound {α : Type*} [AddCommGroup α] [DecidableEq α]
    (B : Finset α) (S : Finset (α × α × α)) (hS : S ⊆ B ×ˢ (B ×ˢ B))
    (U : Finset (α × α)) (hU : (S : Set _).MapsTo (tripleSums (α := α)) (↑U : Set (α × α))) :
    S.card ^ 2 ≤ U.card * ∑ t ∈ B - B, (differencePairs B t).card ^ 3 :=
  (sq_card_le_image_mul_collisions S tripleSums U hU).trans
    (Nat.mul_le_mul_left _ (triple_collision_bound B S hS))


theorem popular_triple_energy_bound {α : Type*} [AddCommGroup α] [DecidableEq α]
    (B R P D : Finset α) (hRB : R ⊆ B) (d k : ℕ)
    (hD : ∀ t ∈ D, d ≤ (differencePairs R t).card)
    (hR : ∀ r ∈ R, k ≤ (B.filter (fun b => r + b ∈ P)).card) :
    (D.card * d * k) ^ 2 ≤
      ((P ×ˢ (B + B)).filter (fun xy => xy.1 - xy.2 ∈ D)).card *
        ∑ t ∈ B - B, (differencePairs B t).card ^ 3 := by
  classical
  let T := (R ×ˢ R).filter (fun rs => rs.1 - rs.2 ∈ D)
  let S := (R ×ˢ (R ×ˢ B)).filter (fun v => v.1 - v.2.1 ∈ D ∧ v.1 + v.2.2 ∈ P)
  let U := (P ×ˢ (B + B)).filter (fun xy => xy.1 - xy.2 ∈ D)
  have hT : D.card * d ≤ T.card := by
    calc
      D.card * d = ∑ _t ∈ D, d := by simp
      _ ≤ ∑ t ∈ D, (differencePairs R t).card := sum_le_sum hD
      _ = T.card := sum_card_fiberwise_eq_card_filter (R ×ˢ R) D (fun rs => rs.1 - rs.2)
  let proj := fun v : α × α × α => (v.1,v.2.1)
  have hproj : (S : Set _).MapsTo proj (↑T : Set _) := by
    intro v hv
    obtain ⟨hv,hd,_⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_product.mp hv).1,(mem_product.mp (mem_product.mp hv).2).1⟩,hd⟩
  have hST : T.card * k ≤ S.card := by
    rw [card_eq_sum_card_fiberwise hproj]
    calc
      T.card * k = ∑ _rs ∈ T, k := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro rs hrs
        obtain ⟨hrs,hd⟩ := mem_filter.mp hrs
        obtain ⟨hr,hs⟩ := mem_product.mp hrs
        apply (hR _ hr).trans
        apply card_le_card_of_injOn (fun b => (rs.1,rs.2,b))
        · intro b hbp
          obtain ⟨hb,hp⟩ := mem_filter.mp hbp
          change (rs.1,rs.2,b) ∈ S.filter (fun v => proj v = rs)
          exact mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_product.mpr ⟨hr,mem_product.mpr ⟨hs,hb⟩⟩,hd,hp⟩,rfl⟩
        · intro a _ b _ he
          exact congrArg (fun v : α × α × α => v.2.2) he
  have hsB : S ⊆ B ×ˢ (B ×ˢ B) := by
    intro v hv
    obtain ⟨hr,hsv⟩ := mem_product.mp (mem_filter.mp hv).1
    obtain ⟨hs,hb⟩ := mem_product.mp hsv
    exact mem_product.mpr ⟨hRB hr,mem_product.mpr ⟨hRB hs,hb⟩⟩
  have hu : (S : Set _).MapsTo (tripleSums (α := α)) (↑U : Set _) := by
    intro v hv
    obtain ⟨hv,hd,hp⟩ := mem_filter.mp hv
    obtain ⟨hs,hb⟩ := mem_product.mp (mem_product.mp hv).2
    change (v.1 + v.2.2, v.2.1 + v.2.2) ∈ U
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,add_mem_add (hRB hs) hb⟩,by simpa using hd⟩
  exact (Nat.pow_le_pow_left ((Nat.mul_le_mul_right k hT).trans hST) 2).trans
    (triple_image_energy_bound B S hsB U hu)


def mixedDifferencePairs {α : Type*} [Sub α] [DecidableEq α]
    (X Y : Finset α) (t : α) : Finset (α × α) :=
  (X ×ˢ Y).filter (fun p => p.1 - p.2 = t)

theorem popular_sum_lifting {α : Type*} [AddCommGroup α] [DecidableEq α]
    (B P D L : Finset α) (m : ℕ)
    (hP : ∀ x ∈ P, m ≤ ((B ×ˢ B).filter (fun ab => ab.1 + ab.2 = x)).card) :
    ((P ×ˢ L).filter (fun xy => xy.1 - xy.2 ∈ D)).card * m ≤
      ∑ t ∈ B-D, (mixedDifferencePairs B D t).card * (mixedDifferencePairs L B t).card := by
  classical
  let U := (P ×ˢ L).filter (fun xy => xy.1 - xy.2 ∈ D)
  let V := ((B ×ˢ B) ×ˢ (L ×ˢ D)).filter (fun p => p.1.1 + p.1.2 - p.2.1 = p.2.2)
  let f := fun p : (α × α) × (α × α) => (p.1.1 + p.1.2,p.2.1)
  have huv : U.card * m ≤ V.card := by
    calc
      U.card * m = ∑ _xy ∈ U, m := by simp
      _ ≤ ∑ xy ∈ U, (V.filter (fun p => f p = xy)).card := by
        apply sum_le_sum
        intro xy hxy
        obtain ⟨hxy,hd⟩ := mem_filter.mp hxy
        obtain ⟨hx,hy⟩ := mem_product.mp hxy
        apply (hP _ hx).trans
        apply card_le_card_of_injOn (fun ab => (ab,xy.2,xy.1-xy.2))
        · intro ab hab
          obtain ⟨hab,he⟩ := mem_filter.mp hab
          change (ab,xy.2,xy.1-xy.2) ∈ V.filter (fun p => f p = xy)
          exact mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_product.mpr ⟨hab,mem_product.mpr ⟨hy,hd⟩⟩,by simp only [he]⟩,
              Prod.ext he rfl⟩
        · intro a _ b _ he
          exact congrArg Prod.fst he
      _ = _ := sum_card_fiberwise_eq_card_filter V U f
      _ ≤ _ := card_filter_le _ _
  let g := fun p : (α × α) × (α × α) => p.1.1 - p.2.2
  have hg : (V : Set _).MapsTo g (↑(B-D : Finset α) : Set _) := by
    intro p hp
    obtain ⟨hb,hd⟩ := mem_product.mp (mem_filter.mp hp).1
    exact sub_mem_sub (mem_product.mp hb).1 (mem_product.mp hd).2
  apply huv.trans
  rw [card_eq_sum_card_fiberwise hg]
  apply sum_le_sum
  intro t _
  rw [← card_product]
  apply card_le_card_of_injOn
    (fun p : (α × α) × (α × α) => ((p.1.1,p.2.2),(p.2.1,p.1.2)))
  · rintro ⟨⟨a,b⟩,⟨y,d⟩⟩ hp
    obtain ⟨hp,ht⟩ := mem_filter.mp hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hab,hyd⟩ := mem_product.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hy,hd⟩ := mem_product.mp hyd
    change a - d = t at ht
    change a + b - y = d at he
    have he' : y - b = a - d := by
      rw [←he]
      abel
    change ((a,d),(y,b)) ∈ mixedDifferencePairs B D t ×ˢ mixedDifferencePairs L B t
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hd⟩,ht⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨hy,hb⟩,he'.trans ht⟩⟩
  · intro p _ q _ he
    simp only [Prod.mk.injEq] at he
    simp only [Prod.ext_iff]
    tauto


theorem mixed_moment_sixth_power {κ : Type*} (I : Finset κ) (u v : κ → ℕ) :
    (∑ t ∈ I, u t * v t) ^ 6 ≤
      (∑ t ∈ I, u t) ^ 3 * (∑ t ∈ I, u t ^ 3) * (∑ t ∈ I, v t ^ 3) ^ 2 := by
  let a := ∑ t ∈ I, u t * v t ^ 2
  let b := ∑ t ∈ I, u t ^ 2 * v t
  have h₁ : (∑ t ∈ I, u t * v t) ^ 2 ≤ (∑ t ∈ I, u t) * a := by
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul I (fun _ _ => Nat.zero_le _)
      (fun _ _ => Nat.zero_le _) (fun i _ => by exact le_of_eq (by ring))
  have h₂ : a ^ 2 ≤ b * ∑ t ∈ I, v t ^ 3 := by
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul I (fun _ _ => Nat.zero_le _)
      (fun _ _ => Nat.zero_le _) (fun i _ => by exact le_of_eq (by ring))
  have h₃ : b ^ 2 ≤ (∑ t ∈ I, u t ^ 3) * a := by
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul I (fun _ _ => Nat.zero_le _)
      (fun _ _ => Nat.zero_le _) (fun i _ => by exact le_of_eq (by ring))
  have ha : a ^ 3 ≤ (∑ t ∈ I, u t ^ 3) * (∑ t ∈ I, v t ^ 3) ^ 2 := by
    by_cases h : a = 0
    · simp [h]
    · apply Nat.le_of_mul_le_mul_left (c := a)
      · calc
          a * a ^ 3 = (a^2)^2 := by ring
          _ ≤ _ := Nat.pow_le_pow_left h₂ 2
          _ = b^2 * (∑ t ∈ I, v t ^ 3)^2 := mul_pow _ _ _
          _ ≤ _ := Nat.mul_le_mul_right _ h₃
          _ = _ := by ring
      · omega
  calc
    _ = ((∑ t ∈ I, u t * v t)^2)^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left h₁ 3
    _ = (∑ t ∈ I, u t)^3 * a^3 := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ ha
    _ = _ := by ring


theorem exists_energy_regularized_subset {α : Type*} (A : Finset α) (hA : A.Nonempty)
    (E : Finset α → ℝ) (j : ℕ) (hj : A.card ≤ 2 ^ j)
    (hE : ∀ B ⊆ A, B.Nonempty → (B.card : ℝ)^2 ≤ E B ∧ E B ≤ (B.card : ℝ)^3) :
    ∃ B ⊆ A, B.Nonempty ∧ A.card ≤ 2 * B.card ∧
      ∀ R ⊆ B, R.Nonempty →
        (1 - 1 / (2 * ((j : ℝ) + 3))) * B.card ≤ R.card → E B / 2 ≤ E R := by
  classical
  let F := A.powerset.filter Finset.Nonempty
  let score := fun X : Finset α => (X.card : ℝ)^(j+3) / E X
  have hAF : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),hA⟩
  obtain ⟨B,hBF,hbest⟩ := F.exists_max_image score ⟨A,hAF⟩
  obtain ⟨hBA,hB⟩ := mem_filter.mp hBF
  have hBA := mem_powerset.mp hBA
  have hn : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hb : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hen : 0 < E A := lt_of_lt_of_le (by positivity) (hE A Subset.rfl hA).1
  have heb : 0 < E B := lt_of_lt_of_le (by positivity) (hE B hBA hB).1
  have hbestA := (div_le_div_iff₀ hen heb).mp (hbest A hAF)
  have hpow : (A.card : ℝ)^j ≤ (B.card : ℝ)^j * B.card := by
    have hraw : (A.card : ℝ)^(j+3) * (B.card : ℝ)^2 ≤
        (B.card : ℝ)^(j+3) * (A.card : ℝ)^3 :=
      (mul_le_mul_of_nonneg_left (hE B hBA hB).1 (by positivity)).trans
        (hbestA.trans (mul_le_mul_of_nonneg_left (hE A Subset.rfl hA).2 (by positivity)))
    apply le_of_mul_le_mul_right (a := (A.card : ℝ)^3 * (B.card : ℝ)^2) _ (by positivity)
    calc
      _ = (A.card : ℝ)^(j+3) * (B.card : ℝ)^2 := by rw [pow_add]; ring
      _ ≤ _ := hraw
      _ = _ := by rw [pow_add]; ring
  refine ⟨B,hBA,hB,?_,?_⟩
  · by_contra! hsize
    have hsize' : 2 * (B.card : ℝ) ≤ A.card := by exact_mod_cast hsize.le
    have h := (pow_le_pow_left₀ (by positivity) hsize' j).trans hpow
    rw [mul_pow, mul_comm ((B.card : ℝ)^j)] at h
    have hsmall := le_of_mul_le_mul_right h (pow_pos hb j)
    have hj' : (A.card : ℝ) ≤ 2^j := by exact_mod_cast hj
    linarith
  · intro R hRB hR hd
    have hRA : R ⊆ A := hRB.trans hBA
    have her : 0 < E R :=
      lt_of_lt_of_le (by positivity) (hE R hRA hR).1
    have hbestR := (div_le_div_iff₀ her heb).mp
      (hbest R (mem_filter.mpr ⟨mem_powerset.mpr hRA,hR⟩))
    let p : ℝ := (j : ℝ)+3
    have hp : 0 < p := by dsimp [p]; positivity
    have hp1 : 1 ≤ p := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) j]
    let z := 1 - 1/(2*p)
    have hz : 0 ≤ z := by dsimp [z]; apply sub_nonneg.mpr; apply (div_le_one (by positivity)).mpr; linarith
    have hbern : 1 / 2 ≤ z^(j+3) := by
      have h := one_add_mul_sub_le_pow (show -1 ≤ z by linarith) (j+3)
      have he : 1 + ((j+3 : ℕ) : ℝ) * (z-1) = 1/2 := by
        push_cast
        change 1 + p * ((1 - 1 / (2 * p)) - 1) = 1/2
        field_simp
        ring
      linarith
    have hden : (1/2:ℝ) * (B.card : ℝ)^(j+3) ≤ (R.card : ℝ)^(j+3) := by
      calc
        _ ≤ z^(j+3) * (B.card : ℝ)^(j+3) := mul_le_mul_of_nonneg_right hbern (by positivity)
        _ = (z * B.card)^(j+3) := (mul_pow _ _ _).symm
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hz hb.le) hd _
    have hh := (mul_le_mul_of_nonneg_right hden heb.le).trans hbestR
    apply le_of_mul_le_mul_right (a := (B.card : ℝ)^(j+3)) _ (by positivity)
    convert hh using 1 <;> ring

theorem popular_sums_and_rich_rows {α : Type*} [AddCommGroup α] [DecidableEq α]
    (B : Finset α) (hB : B.Nonempty) (w : ℕ) :
    ∃ P ⊆ B+B, ∃ R ⊆ B,
      (∀ x ∈ P, B.card^2 ≤ w*(B+B).card*((B ×ˢ B).filter (fun z => z.1+z.2=x)).card) ∧
      (∀ r ∈ R, B.card ≤ 2*(B.filter (fun b => r+b ∈ P)).card) ∧
      w*(B.card-R.card) ≤ 2*B.card := by
  classical
  let L := B+B
  let r := fun x => ((B ×ˢ B).filter (fun p => p.1+p.2=x)).card
  let P := L.filter (fun x => B.card^2 ≤ w*L.card*r x)
  let R := B.filter (fun x => B.card ≤ 2*(B.filter (fun b => x+b ∈ P)).card)
  let Z := (B ×ˢ B).filter (fun p => p.1+p.2 ∉ P)
  have hcardL : 0 < L.card := card_pos.mpr (hB.add hB)
  have hz : w*Z.card ≤ B.card^2 := by
    have hf : Z.card = ∑ x ∈ L, (Z.filter (fun p => p.1+p.2=x)).card :=
      card_eq_sum_card_fiberwise (fun p hp => by
        obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
        exact add_mem_add ha hb)
    apply Nat.le_of_mul_le_mul_left (c := L.card) _ hcardL
    calc
      L.card * (w * Z.card) = ∑ x ∈ L, (w*L.card)*(Z.filter (fun p => p.1+p.2=x)).card := by
        rw [hf, ←mul_sum]; ring
      _ ≤ ∑ _x ∈ L, B.card^2 := by
        apply sum_le_sum
        intro x hx
        by_cases hxp : x ∈ P
        · have he : Z.filter (fun p => p.1+p.2=x) = ∅ := by
            apply filter_eq_empty_iff.mpr
            intro p hp hp'
            exact (mem_filter.mp hp).2 (hp' ▸ hxp)
          simp [he]
        · have hlt : w*L.card*r x < B.card^2 := by
            by_contra! hlt
            exact hxp (mem_filter.mpr ⟨hx,hlt⟩)
          refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans hlt.le
          intro p hp
          obtain ⟨hp,e⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨(mem_filter.mp hp).1,e⟩
      _ = _ := by simp
  have hrows : (B\R).card*B.card ≤ 2*Z.card := by
    calc
      (B\R).card*B.card = ∑ _x ∈ B\R, B.card := by simp
      _ ≤ ∑ x ∈ B\R, 2*(Z.filter (fun p => p.1=x)).card := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hx,hxr⟩ := mem_sdiff.mp hx
        have hlt : 2*(B.filter (fun b => x+b ∈ P)).card < B.card := by
          by_contra! hn
          exact hxr (mem_filter.mpr ⟨hx,hn⟩)
        have hs := card_filter_add_card_filter_not (s := B) (p := fun b => x+b ∈ P)
        have hi : (B.filter (fun b => x+b ∉ P)).card ≤ (Z.filter (fun p => p.1=x)).card := by
          apply card_le_card_of_injOn (fun b => (x,b))
          · intro b hb
            obtain ⟨hb,he⟩ := mem_filter.mp hb
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hb⟩,he⟩,rfl⟩
          · intro _ _ _ _ h
            exact congrArg Prod.snd h
        omega
      _ = 2*∑ x ∈ B\R, (Z.filter (fun p => p.1=x)).card := (mul_sum ..).symm
      _ ≤ _ := Nat.mul_le_mul_left 2
        (le_trans (by rw [sum_card_fiberwise_eq_card_filter]) (card_filter_le _ _))
  refine ⟨P,filter_subset _ _,R,filter_subset _ _,(fun _ hx => (mem_filter.mp hx).2),
    (fun _ hx => (mem_filter.mp hx).2),?_⟩
  rw [← card_sdiff_of_subset (show R ⊆ B from filter_subset _ _)]
  apply Nat.le_of_mul_le_mul_right (c := B.card) _ (card_pos.mpr hB)
  calc
    _ = w*((B\R).card*B.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left w hrows
    _ = 2*(w*Z.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 hz
    _ = _ := by ring


theorem mixed_difference_mass {α : Type*} [AddCommGroup α] [DecidableEq α]
    (A B I : Finset α) :
    (∑ t ∈ I, (mixedDifferencePairs A B t).card) ≤ A.card * B.card := by
  classical
  calc
    _ = ((A ×ˢ B).filter (fun x => x.1-x.2 ∈ I)).card :=
      sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ _ := (card_filter_le _ _).trans_eq (card_product _ _)

theorem mixed_difference_moment_subset {α : Type*} [AddCommGroup α] [DecidableEq α]
    (A B I : Finset α) (k : ℕ) (hk : k ≠ 0) :
    (∑ t ∈ I, (mixedDifferencePairs A B t).card ^ k) ≤
      ∑ t ∈ A-B, (mixedDifferencePairs A B t).card ^ k := by
  classical
  apply sum_le_sum_of_ne_zero
  intro t _ hn
  have h := card_pos.mp (Nat.pos_of_ne_zero (fun he => hn (by rw [he,zero_pow hk])))
  obtain ⟨p,hp⟩ := h
  obtain ⟨hp,ht⟩ := mem_filter.mp hp
  exact ht ▸ sub_mem_sub (mem_product.mp hp).1 (mem_product.mp hp).2

theorem mixed_difference_moment_swap {α : Type*} [AddCommGroup α] [DecidableEq α]
    (A B : Finset α) (k : ℕ) :
    (∑ t ∈ A-B, (mixedDifferencePairs A B t).card ^ k) =
      ∑ t ∈ B-A, (mixedDifferencePairs B A t).card ^ k := by
  classical
  have hs : ∀ (X Y : Finset α) t, t ∈ X-Y → -t ∈ Y-X := by
    intro X Y t ht
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp ht
    simpa only [neg_sub] using sub_mem_sub hb ha
  apply sum_nbij' (fun t => -t) (fun t => -t) (fun t ht => hs _ _ t ht)
    (fun t ht => hs _ _ t ht) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
  intro t _
  congr 1
  apply card_nbij' Prod.swap Prod.swap
  · intro p hp
    obtain ⟨hp,ht⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hp).2,(mem_product.mp hp).1⟩,
      by change p.2-p.1 = -t; rw [←ht, neg_sub]⟩
  · intro p hp
    obtain ⟨hp,ht⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hp).2,(mem_product.mp hp).1⟩,
      by change p.2-p.1 = t; rw [← neg_neg t, ←ht, neg_sub]⟩
  · intro _ _; rfl
  · intro _ _; rfl

def momentThree {α : Type*} [AddCommGroup α] [DecidableEq α] (A B : Finset α) : ℕ :=
  ∑ t ∈ A-B, (mixedDifferencePairs A B t).card ^ 3

theorem dyadic_popular_moment_bound {α : Type*} [AddCommGroup α] [DecidableEq α]
    (B R D P : Finset α) (hRB : R ⊆ B) (d k m : ℕ)
    (hD : ∀ t ∈ D, d ≤ (differencePairs R t).card)
    (hR : ∀ r ∈ R, k ≤ (B.filter (fun b => r + b ∈ P)).card)
    (hP : ∀ x ∈ P, m ≤ ((B ×ˢ B).filter (fun ab => ab.1 + ab.2 = x)).card) :
    (D.card*d*k)^12 * m^6 ≤ (momentThree B B)^6 *
      (B.card * D.card)^3 * momentThree B D * (momentThree B (B+B))^2 := by
  classical
  let U := ((P ×ˢ (B+B)).filter (fun xy => xy.1-xy.2 ∈ D)).card
  let I := B-D
  let u := fun t => (mixedDifferencePairs B D t).card
  let v := fun t => (mixedDifferencePairs (B+B) B t).card
  have h1 : (D.card*d*k)^2 ≤ U * momentThree B B := popular_triple_energy_bound B R P D hRB d k hD hR
  have h2 : U*m ≤ ∑ t ∈ I, u t * v t := popular_sum_lifting B P D _ m hP
  have h3 := mixed_moment_sixth_power I u v
  have hm := mixed_difference_mass B D I
  have hvc : (∑ t ∈ I, v t ^ 3) ≤ momentThree B (B+B) :=
    (mixed_difference_moment_subset (B+B) B I 3 (by decide)).trans_eq
      (mixed_difference_moment_swap (B+B) B 3)
  calc
    _ = (((D.card*d*k)^2)*m)^6 := by ring
    _ ≤ ((U*m)*momentThree B B)^6 := Nat.pow_le_pow_left
          ((Nat.mul_le_mul_right m h1).trans_eq (by ring)) 6
    _ ≤ ((∑ t ∈ I, u t*v t)*momentThree B B)^6 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h2) 6
    _ = (momentThree B B)^6 * (∑ t ∈ I, u t*v t)^6 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h3
    _ ≤ (momentThree B B)^6 * ((B.card*D.card)^3 * momentThree B D * (momentThree B (B+B))^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 3))
        (Nat.pow_le_pow_left hvc 2))
    _ = _ := by ring


def secondDifferenceEnergy {α : Type*} [AddCommGroup α] [DecidableEq α] (B : Finset α) : ℕ :=
  ∑ t ∈ B-B, (differencePairs B t).card ^ 2

theorem difference_degree_le {α : Type*} [AddCommGroup α] [DecidableEq α]
    (B : Finset α) (t : α) : (differencePairs B t).card ≤ B.card := by
  classical
  apply card_le_card_of_injOn Prod.fst (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
  intro p hp q hq e
  have ep := (mem_filter.mp hp).2
  have eq := (mem_filter.mp hq).2
  apply Prod.ext e
  change p.1 - p.2 = t at ep
  change q.1 - q.2 = t at eq
  rw [e] at ep
  exact sub_right_inj.mp (ep.trans eq.symm)

theorem second_energy_range {α : Type*} [AddCommGroup α] [DecidableEq α]
    (B : Finset α) : B.card^2 ≤ secondDifferenceEnergy B ∧ secondDifferenceEnergy B ≤ B.card^3 := by
  classical
  have hmass : (∑ t ∈ B-B, (differencePairs B t).card) = B.card^2 := by
    rw [sq,← card_product]
    exact (card_eq_sum_card_fiberwise (s := B ×ˢ B) (f := fun p => p.1-p.2)
      (t := B-B) (fun p hp => sub_mem_sub (mem_product.mp hp).1 (mem_product.mp hp).2)).symm
  constructor
  · rw [←hmass]
    exact sum_le_sum (fun t _ => Nat.le_self_pow (by decide) _)
  · calc
      _ ≤ ∑ t ∈ B-B, B.card * (differencePairs B t).card := by
        apply sum_le_sum
        intro t _
        rw [sq]
        exact Nat.mul_le_mul_right _ (difference_degree_le B t)
      _ = _ := by rw [←mul_sum,hmass]; ring

theorem second_energy_cauchy {α : Type*} [AddCommGroup α] [DecidableEq α]
    (B : Finset α) : B.card ^ 4 ≤ (B+B).card * secondDifferenceEnergy B := by
  classical
  let f := fun p : α × α => p.1+p.2
  have h := sq_card_le_image_mul_collisions (B ×ˢ B) f (B+B)
    (fun p hp => add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2)
  let C := ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun p => f p.1 = f p.2)
  let g := fun p : (α × α) × (α × α) => p.1.1-p.2.1
  have hm : (C : Set _).MapsTo g (↑(B-B : Finset α) : Set _) := by
    intro p hp
    obtain ⟨hv,hw⟩ := mem_product.mp (mem_filter.mp hp).1
    exact sub_mem_sub (mem_product.mp hv).1 (mem_product.mp hw).1
  have hce : C.card ≤ secondDifferenceEnergy B := by
    rw [card_eq_sum_card_fiberwise hm]
    apply sum_le_sum
    intro t _
    rw [sq,← card_product]
    apply card_le_card_of_injOn (fun p : (α×α)×(α×α) => ((p.1.1,p.2.1),(p.2.2,p.1.2)))
    · intro p hp
      obtain ⟨hp,ht⟩ := mem_filter.mp hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hp,hq⟩ := mem_product.mp hp
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      obtain ⟨hc,hd⟩ := mem_product.mp hq
      change p.1.1 - p.2.1 = t at ht
      change p.1.1 + p.1.2 = p.2.1 + p.2.2 at he
      have ht' : p.2.2-p.1.2=t := by
        rw [← ht,sub_eq_sub_iff_add_eq_add]
        simpa only [add_comm] using he.symm
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,ht⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨hd,hb⟩,ht'⟩⟩
    · intro p _ q _ he
      simp only [Prod.mk.injEq] at he
      simp only [Prod.ext_iff]
      tauto
  calc
    B.card^4 = (B ×ˢ B).card^2 := by rw [card_product]; ring
    _ ≤ _ := h
    _ ≤ _ := Nat.mul_le_mul_left _ hce

theorem second_energy_dyadic {α : Type*} [AddCommGroup α] [DecidableEq α] (R : Finset α)
    (hR : R.Nonempty) :
    ∃ (D : Finset α) (v : ℕ), D.Nonempty ∧ 0 < v ∧ D ⊆ R-R ∧
      (∀ t ∈ D, v ≤ (differencePairs R t).card) ∧
      secondDifferenceEnergy R ≤ 4*(Nat.log 2 R.card+1)*D.card*v^2 := by
  classical
  let r := fun t => (differencePairs R t).card
  let K := range (Nat.log 2 R.card+1)
  let F := fun j => (R-R).filter (fun t => Nat.log 2 (r t) = j)
  have pos (t : α) (ht : t ∈ R-R) : 0 < r t := by
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp ht
    exact card_pos.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩
  have hband (j : ℕ) (t : α) (ht : t ∈ F j) : 2^j ≤ r t ∧ r t ≤ 2*2^j := by
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    rw [← he]
    exact ⟨Nat.pow_log_le_self 2 (pos t ht).ne', by
      simpa only [pow_succ'] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r t)).le⟩
  have hs : (∑ j ∈ K, ∑ t ∈ F j, r t^2) = secondDifferenceEnergy R :=
    sum_fiberwise_of_maps_to (fun t _ => mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_monotone (difference_degree_le R t)))) _
  obtain ⟨l,hl,hlmax⟩ := K.exists_max_image (fun j => (F j).card*(2^j)^2)
    ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hE : secondDifferenceEnergy R ≤ 4*(Nat.log 2 R.card+1)*(F l).card*(2^l)^2 := by
    rw [←hs]
    calc
      _ ≤ ∑ _j ∈ K, 4*((F l).card*(2^l)^2) := by
        apply sum_le_sum
        intro j hj
        calc
          _ ≤ ∑ _t ∈ F j, (2*2^j)^2 := sum_le_sum (fun t ht => Nat.pow_le_pow_left (hband j t ht).2 _)
          _ = 4*((F j).card*(2^j)^2) := by rw [sum_const, nsmul_eq_mul]; simp only [Nat.cast_id]; ring
          _ ≤ _ := Nat.mul_le_mul_left 4 (hlmax _ hj)
      _ = _ := by simp [K]; ring
  have hn : (F l).Nonempty := by
    rw [←card_pos]
    by_contra! hn
    have he := (second_energy_range R).1.trans hE
    rw [Nat.eq_zero_of_le_zero hn] at he
    simp at he
    exact hR.ne_empty he
  exact ⟨F l,2^l,hn,by positivity, filter_subset _ _,fun t ht => (hband l t ht).1,hE⟩


/-- Regularization, dyadic pigeonholing, and the popular triples bound with all
multiplicity thresholds rounded upwards. -/
theorem regularized_moments {α : Type*} [AddCommGroup α] [DecidableEq α]
    (A : Finset α) (hA : A.Nonempty) (j : ℕ) (hj : A.card ≤ 2^j) :
    ∃ B ⊆ A, B.Nonempty ∧ A.card ≤ 2*B.card ∧
      ∃ R ⊆ B, R.Nonempty ∧ ∃ (D : Finset α) (v k m : ℕ),
        D.Nonempty ∧ 0 < v ∧ D ⊆ R-R ∧
        (∀ t ∈ D, v ≤ (differencePairs R t).card) ∧
        secondDifferenceEnergy B ≤ 8*(Nat.log 2 A.card+1)*D.card*v^2 ∧
        B.card ≤ 2*k ∧ B.card^2 ≤ (4*(j+3))*(B+B).card*m ∧
        (D.card*v*k)^12 * m^6 ≤ (momentThree B B)^6 *
          (B.card * D.card)^3 * momentThree B D * (momentThree B (B+B))^2 := by
  classical
  obtain ⟨B,hBA,hB,hBl,hreg⟩ := exists_energy_regularized_subset A hA
    (fun X => (secondDifferenceEnergy X:ℝ)) j hj (fun X _ _ => by exact_mod_cast second_energy_range X)
  let w := 4*(j+3)
  obtain ⟨P,_,R,hRB,hP,hR,hsize⟩ := popular_sums_and_rich_rows B hB w
  have hcard := card_le_card hRB
  have hsize' : (4*((j:ℝ)+3))*((B.card:ℝ)-R.card) ≤ 2*B.card := by
    exact_mod_cast (show 4*(j+3)*(B.card-R.card) ≤ 2*B.card from hsize)
  have hden : 0 < 2*((j:ℝ)+3) := by positivity
  have hdense : (1-1/(2*((j:ℝ)+3)))*B.card ≤ R.card := by
    apply (mul_le_mul_iff_of_pos_right hden).mp
    field_simp
    linarith
  have hRne : R.Nonempty := by
    apply card_pos.mp
    have hbpos : (0:ℝ)<B.card := by exact_mod_cast hB.card_pos
    have hf : (0:ℝ) < 1-1/(2*((j:ℝ)+3)) := by
      have h := (div_lt_one hden).mpr (show 1 < 2*((j:ℝ)+3) by linarith [Nat.cast_nonneg (α:=ℝ) j])
      linarith
    exact_mod_cast (mul_pos hf hbpos).trans_le hdense
  have he := hreg R hRB hRne hdense
  have hbe : secondDifferenceEnergy B ≤ 2*secondDifferenceEnergy R := by
    exact_mod_cast (show (secondDifferenceEnergy B:ℝ) ≤ 2*secondDifferenceEnergy R by linarith)
  obtain ⟨D,v,hD,hv,hDR,hrep,hdy⟩ := second_energy_dyadic R hRne
  have hlog := Nat.log_monotone (b:=2) ((card_le_card hRB).trans (card_le_card hBA))
  have hdy' : secondDifferenceEnergy B ≤ 8*(Nat.log 2 A.card+1)*D.card*v^2 := by
    calc
      _ ≤ 2*(4*(Nat.log 2 R.card+1)*D.card*v^2) := hbe.trans (Nat.mul_le_mul_left _ hdy)
      _ ≤ 2*(4*(Nat.log 2 A.card+1)*D.card*v^2) := by gcongr
      _ = _ := by ring
  let k : ℕ := B.card ⌈/⌉ 2
  let m : ℕ := B.card^2 ⌈/⌉ (w*(B+B).card)
  have hws : 0 < w*(B+B).card := Nat.mul_pos (by dsimp [w]; positivity) (hB.add hB).card_pos
  have hk := (ceilDiv_le_iff_le_mul (by decide : 0 < (2:ℕ))).mp (le_refl k)
  have hm := (ceilDiv_le_iff_le_mul hws).mp (le_refl m)
  exact ⟨B,hBA,hB,hBl,R,hRB,hRne,D,v,k,m,hD,hv,hDR,hrep,hdy',hk,hm,
    dyadic_popular_moment_bound B R D P hRB v k m hrep
      (fun r hr => (ceilDiv_le_iff_le_mul (by decide : 0 < (2:ℕ))).mpr (hR r hr))
      (fun x hx => (ceilDiv_le_iff_le_mul hws).mpr (hP x hx))⟩


/-- Equation (24), eliminating the row and sum multiplicity thresholds. -/
theorem regularized_moments_bound {d v n s w t p c k m u x y : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hv : 0 ≤ v) (_hs : 0 ≤ s) (_hw : 0 ≤ w)
    (ht : 0 ≤ t) (_hp : 0 ≤ p) (hc : 0 ≤ c)
    (_hk : 0 ≤ k) (_hm : 0 ≤ m) (hu : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hrow : n ≤ 2*k) (hsum : n^2 ≤ w*s*m)
    (hcomb : (d*v*k)^12*m^6 ≤ u^6*(n*d)^3*x*y^2)
    (hBB : t^3*u ≤ c*p^4*n^2) (hBD : t^3*x ≤ c*p^4*d^2)
    (hBS : t^3*y ≤ c*p^4*s^2) :
    d^7*v^12*n^9*t^27 ≤ (2^12*w^6*c^9)*p^36*s^10 := by
  apply (mul_le_mul_iff_of_pos_right (show 0 < d^5*n^15 by positivity)).mp
  calc
    _ = (d*v*n)^12*(n^2)^6*t^27 := by ring
    _ ≤ (d*v*(2*k))^12*(w*s*m)^6*t^27 := by gcongr
    _ = (2^12*w^6*s^6)*((d*v*k)^12*m^6)*t^27 := by ring
    _ ≤ (2^12*w^6*s^6)*(u^6*(n*d)^3*x*y^2)*t^27 := by gcongr
    _ = (2^12*w^6*s^6)*(n*d)^3*(t^3*u)^6*(t^3*x)*(t^3*y)^2 := by ring
    _ ≤ (2^12*w^6*s^6)*(n*d)^3*(c*p^4*n^2)^6*(c*p^4*d^2)*(c*p^4*s^2)^2 := by gcongr
    _ = _ := by ring


/-- The regularized product-representation estimate for Theorem 5(i). -/
theorem regularized_product_theorem :
  ∃ loss : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (A P Q : Finset ℝ) (t : ℕ),
    A.Nonempty → (∀ a ∈ A, 0 < a) → (∀ p ∈ P, 0 < p) → (∀ q ∈ Q, 0 < q) →
    A.card ≤ P.card → Q.card=P.card → 1 ≤ t →
    (∀ a ∈ A, t ≤ ((P ×ˢ Q).filter (fun z => z.1*z.2=a)).card) →
    ∃ B ⊆ A, A.card ≤ 2*B.card ∧
      (B.card:ℝ)^41*(t:ℝ)^33 ≤ C*((B+B).card:ℝ)^19*(P.card:ℝ)^44*
        ((Nat.log 2 A.card+3:ℕ):ℝ)^loss := by
  classical
  obtain ⟨cu,hcu,hu⟩ := cubic_difference_energy
  obtain ⟨cr,hcr,hr⟩ := rich_difference_bound
  refine ⟨24,2^12*8^6*cu^9*(cr*8)^2*8^7,by positivity,?_⟩
  intro A P Q t hA _ hP _ hAP hQP ht hrep
  let j := Nat.log 2 A.card + 1
  let L : ℝ := ((Nat.log 2 A.card + 3 : ℕ) : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  have hj : A.card ≤ 2^j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  obtain ⟨B,hBA,hB,hBl,R,hRB,hR,D,v,k,m,hD,hv,hDR,hrepD,he,hk,hm,hmom⟩ :=
    regularized_moments A hA j hj
  have hsz := card_le_card hBA
  have hBP : B.card ≤ P.card := hsz.trans hAP
  have hPP : 0 < P.card := hB.card_pos.trans_le hBP
  have hnz : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).ne'
  have hnn (S : Finset ℝ) (hS : S.Nonempty) : P.card*B.card ≤ Q.card^2*S.card := by
    rw [hQP]
    calc
      _ ≤ P.card*P.card := Nat.mul_le_mul_left _ hBP
      _ ≤ _ := by rw [← sq]; exact Nat.le_mul_of_pos_right _ hS.card_pos
  have cub (S : Finset ℝ) (hS : S.Nonempty) :
      (t:ℝ)^3*(momentThree B S:ℝ) ≤ (cu*L)*(P.card:ℝ)^4*(S.card:ℝ)^2 := by
    have h := hu B S P Q t hnz (hnn S hS) (fun b hb => hrep b (hBA hb))
    have hsup : differenceSupport B S = B-S := by
      ext z
      constructor
      · intro h
        obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp h
        exact sub_mem_sub (mem_product.mp hp).1 (mem_product.mp hp).2
      · intro h
        obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp h
        exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
    have hoff : (↑(Nat.log 2 B.card + 1 : ℕ):ℝ) ≤ L := by
      dsimp [L]
      exact_mod_cast (show Nat.log 2 B.card + 1 ≤ Nat.log 2 A.card + 3 by
        have hlog := Nat.log_monotone (b:=2) hsz
        omega)
    unfold momentThree
    push_cast
    rw [hsup,hQP] at h
    calc
      _ ≤ _ := h
      _ ≤ cu*((P.card:ℝ)*P.card*S.card)^2*L := by gcongr
      _ = _ := by ring
  have hrr : P.card * D.card ≤ (Q.card * R.card)^2 := by
    rw [hQP,mul_pow]
    have hd := (card_le_card hDR).trans (card_image₂_le (·-·) R R)
    calc
      _ ≤ P.card * (R.card*R.card) := Nat.mul_le_mul_left _ hd
      _ ≤ _ := by rw [← sq]; gcongr; exact Nat.le_self_pow (by decide) _
  have hrich := hr R R D P Q t v hnz hrr
    (fun r hr' => hrep r (hBA (hRB hr'))) hrepD
  rw [hQP] at hrich
  have hdiff : ((t:ℝ)*v)^3*(D.card:ℝ) ≤ cr*(P.card:ℝ)^4*(B.card:ℝ)^2 := by
    calc
      _ ≤ _ := hrich
      _ ≤ cr*((P.card:ℝ)*P.card*B.card)^2 := by
        have hrc : (R.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card hRB
        gcongr
      _ = _ := by ring
  have hdy : (secondDifferenceEnergy B:ℝ) ≤ (8*L)*(D.card:ℝ)*(v:ℝ)^2 := by
    calc
      _ ≤ 8*(↑(Nat.log 2 A.card+1:ℕ):ℝ)*(D.card:ℝ)*(v:ℝ)^2 := by exact_mod_cast he
      _ ≤ _ := by gcongr; dsimp [L]; exact_mod_cast (by omega : Nat.log 2 A.card+1 ≤ Nat.log 2 A.card+3)
  have h25 : (v:ℝ)*(t:ℝ)^3*(secondDifferenceEnergy B:ℝ) ≤
      (cr*(8*L))*(P.card:ℝ)^4*(B.card:ℝ)^2 := by
    calc
      _ ≤ (v:ℝ)*(t:ℝ)^3*((8*L)*(D.card:ℝ)*(v:ℝ)^2) := by gcongr
      _ = (8*L)*(((t:ℝ)*v)^3*(D.card:ℝ)) := by ring
      _ ≤ (8*L)*(cr*(P.card:ℝ)^4*(B.card:ℝ)^2) := by gcongr
      _ = _ := by ring
  have hw : (↑(4*(j+3):ℕ):ℝ) ≤ 8*L := by
    dsimp [j,L]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 A.card)]
  have hs : (B.card:ℝ)^2 ≤ (8*L)*((B+B).card:ℝ)*(m:ℝ) := by
    calc
      _ ≤ (↑(4*(j+3):ℕ):ℝ)*((B+B).card:ℝ)*(m:ℝ) := by exact_mod_cast hm
      _ ≤ _ := by gcongr
  have h24 := regularized_moments_bound (d:=(D.card:ℝ)) (v:=(v:ℝ)) (n:=(B.card:ℝ))
    (s:=((B+B).card:ℝ)) (w:=8*L) (t:=(t:ℝ)) (p:=(P.card:ℝ)) (c:=cu*L)
    (k:=(k:ℝ)) (m:=(m:ℝ)) (u:=(momentThree B B:ℝ)) (x:=(momentThree B D:ℝ))
    (y:=(momentThree B (B+B):ℝ)) (by exact_mod_cast hD.card_pos) (by exact_mod_cast hB.card_pos)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hk) hs (by exact_mod_cast hmom) (cub B hB) (cub D hD) (cub (B+B) (hB.add hB))
  have hepos : 0 < (secondDifferenceEnergy B:ℝ) := by
    exact_mod_cast (pow_pos hB.card_pos 2).trans_le (second_energy_range B).1
  have H := eliminate_regularized_energy
    (by exact_mod_cast hB.card_pos) (by exact_mod_cast (hB.add hB).card_pos)
    (by exact_mod_cast hPP) (by exact_mod_cast ht) (by exact_mod_cast hD.card_pos)
    (by exact_mod_cast hv) hepos (by positivity) (by positivity) (by positivity)
    h24 h25 hdy (by exact_mod_cast second_energy_cauchy B)
  exact ⟨B,hBA,hBl,H.trans_eq (by dsimp [L]; ring)⟩

end RudnevStevens
