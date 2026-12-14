import Conjectures.Goldbach.R32SidonSinger
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

def scSid (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d → b - a = d - c → a = c ∧ b = d

def scD (S : Finset ℕ) :=
  ((S ×ˢ S).filter (fun p => p.1 < p.2)).image (fun p => p.2 - p.1)

-- Every nonzero cyclic difference occurs exactly once.
private theorem sc_diff_inj {n : ℕ} (S : Finset (ZMod n))
    (hsid : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a+b=c+d →
      Multiset.ofList [a,b] = Multiset.ofList [c,d])
    {a b c d : ZMod n} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hne : a ≠ b) (he : a - b = c - d) : a = c ∧ b = d := by
  have h := hsid a ha d hd c hc b hb (sub_eq_sub_iff_add_eq_add.mp he)
  have hm : a ∈ Multiset.ofList [c,b] := by
    rw [← h]
    exact Multiset.mem_coe.mpr (by simp)
  have hac : a = c := by
    have hu : a ∈ [c,b] := Multiset.mem_coe.mp hm
    simpa [hne] using hu
  subst c
  exact ⟨rfl, sub_right_injective he⟩

private theorem sc_perfect {n : ℕ} [NeZero n] (S : Finset (ZMod n))
    (hcount : S.card * S.card - S.card = n - 1)
    (hsid : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a+b=c+d →
      Multiset.ofList [a,b] = Multiset.ofList [c,d])
    (u : ZMod n) (hu : u ≠ 0) : ∃ a ∈ S, ∃ b ∈ S, a - b = u := by
  let f := fun p : ZMod n × ZMod n => p.1 - p.2
  have hinj : Set.InjOn f (S.offDiag : Set (ZMod n × ZMod n)) := by
    intro p hp q hq he
    obtain ⟨hp1,hp2,hpne⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨hq1,hq2,_⟩ := Finset.mem_offDiag.mp hq
    obtain ⟨e1,e2⟩ := sc_diff_inj S hsid hp1 hp2 hq1 hq2 hpne he
    exact Prod.ext e1 e2
  have him : S.offDiag.image f = Finset.univ.erase 0 := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_erase.mpr
        ⟨sub_ne_zero.mpr (Finset.mem_offDiag.mp hw).2.2, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injOn hinj, Finset.offDiag_card, hcount,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hu' : u ∈ S.offDiag.image f := him.symm ▸ Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hu'
  obtain ⟨hp1,hp2,_⟩ := Finset.mem_offDiag.mp hp
  exact ⟨p.1,hp1,p.2,hp2,he⟩

private def sc_lift {n : ℕ} (S : Finset (ZMod n)) (x : ZMod n) : Finset ℕ :=
  S.image (fun a => (a + x).val)

private theorem sc_lift_sidon {n : ℕ} [NeZero n] (S : Finset (ZMod n))
    (hsid : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a+b=c+d →
      Multiset.ofList [a,b] = Multiset.ofList [c,d])
    (x : ZMod n) : scSid (sc_lift S x) := by
  intro i hi j hj k hk l hl hij hkl he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hl
  have he' := congrArg (fun m : ℕ => (m : ZMod n)) he
  simp only [Nat.cast_sub hij.le, Nat.cast_sub hkl.le, ZMod.natCast_zmod_val, add_sub_add_right_eq_sub] at he'
  have hne : b ≠ a := by
    intro h
    subst b
    exact lt_irrefl _ hij
  obtain ⟨rfl,rfl⟩ := sc_diff_inj S hsid hb ha hd hc hne he'
  exact ⟨rfl,rfl⟩
-- For a represented cyclic difference d, only the cuts inside its arc can lose it.
-- Unwrapping the cycle at a random cut loses at most d cuts for difference d.
private theorem sc_lost_at {n : ℕ} [NeZero n] (S : Finset (ZMod n))
    (d : ℕ) (hd0 : 0 < d) (hdn : d < n)
    {a b : ZMod n} (ha : a ∈ S) (hb : b ∈ S) (he : a - b = d) :
    ((Finset.univ : Finset (ZMod n)).filter (fun x => d ∉ scD (sc_lift S x))).card ≤ d := by
  suffices ((Finset.univ : Finset (ZMod n)).filter (fun x => d ∉ scD (sc_lift S x))).card ≤
      (Finset.range d).card by simpa using this
  refine Finset.card_le_card_of_injOn (fun x => (a + x).val) ?_ ?_
  · intro x hx
    have hax : a + x = (b + x) + (d : ZMod n) := by
      rw [← he, add_comm (b+x), ← add_assoc, sub_add_cancel]
    have hdv := ZMod.val_natCast_of_lt hdn
    rcases lt_or_ge ((b + x).val + (d : ZMod n).val) n with h | h
    · exfalso
      have hh : (a + x).val = (b + x).val + d := by
        rw [hax, ZMod.val_add_of_lt h, hdv]
      have ha' : (a + x).val ∈ sc_lift S x := Finset.mem_image.mpr ⟨a,ha,rfl⟩
      have hb' : (b + x).val ∈ sc_lift S x := Finset.mem_image.mpr ⟨b,hb,rfl⟩
      apply (Finset.mem_filter.mp hx).2
      refine Finset.mem_image.mpr ⟨((b + x).val, (a + x).val), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hb',ha'⟩, ?_⟩, ?_⟩
      · change (b + x).val < (a + x).val
        omega
      · change (a + x).val - (b + x).val = d
        omega
    · apply Finset.mem_range.mpr
      change (a + x).val < d
      rw [hax, ZMod.val_add_of_le h, hdv]
      have := ZMod.val_lt (b+x)
      omega
  · intro x hx y hy h
    exact add_left_cancel (ZMod.val_injective n h)

private theorem sc_lost_average {n : ℕ} [NeZero n] (S : Finset (ZMod n))
    (M : ℕ)
    (h : ∀ d ∈ Finset.Icc 1 M, ((Finset.univ : Finset (ZMod n)).filter
      (fun x => d ∉ scD (sc_lift S x))).card ≤ M) :
    ∃ x : ZMod n, n * ((Finset.Icc 1 M) \ scD (sc_lift S x)).card ≤ M^2 := by
  let F := fun x : ZMod n => ((Finset.Icc 1 M) \ scD (sc_lift S x)).card
  have hf (x : ZMod n) : F x = ∑ d ∈ Finset.Icc 1 M, if d ∉ scD (sc_lift S x) then 1 else 0 := by
    rw [← Finset.card_filter]
    unfold F
    congr 1
    ext d
    simp
  have hb : (∑ x : ZMod n, F x) ≤ M^2 := by
    simp_rw [hf]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _d ∈ Finset.Icc 1 M, M := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [← Finset.card_filter]
        exact h d hd
      _ = M^2 := by simp [Nat.card_Icc, sq]
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ F
    (Finset.univ_nonempty : (Finset.univ : Finset (ZMod n)).Nonempty)
  refine ⟨x, le_trans ?_ hb⟩
  calc
    n * F x = ∑ _y : ZMod n, F x := by simp [ZMod.card]
    _ ≤ ∑ y : ZMod n, F y := Finset.sum_le_sum hx

theorem sc_rotate (q M : ℕ) (hM : M < q^2+q+1) (S : Finset (ZMod (q^2+q+1)))
    (hS : S.card = q+1)
    (hsid : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a+b=c+d →
      Multiset.ofList [a,b] = Multiset.ofList [c,d]) :
    ∃ A : Finset ℕ, A ⊆ Finset.range (q^2+q+1) ∧ A.card ≤ q+1 ∧ scSid A ∧
      (q^2+q+1) * ((Finset.Icc 1 M) \ scD A).card ≤ M^2 := by
  have hcnt : S.card * S.card - S.card = q^2+q+1 - 1 := by
    rw [hS, show (q+1)*(q+1) = q^2+q+(q+1) by ring]
    omega
  have hav (d : ℕ) (hd : d ∈ Finset.Icc 1 M) :
      ((Finset.univ : Finset (ZMod (q^2+q+1))).filter
        (fun x => d ∉ scD (sc_lift S x))).card ≤ M := by
    obtain ⟨hd0,hdM⟩ := Finset.mem_Icc.mp hd
    have hdn := hdM.trans_lt hM
    have hne : (d : ZMod (q^2+q+1)) ≠ 0 := by
      intro hz
      have h := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hdn, ZMod.val_zero] at h
      omega
    obtain ⟨a,ha,b,hb,he⟩ := sc_perfect S hcnt hsid _ hne
    exact (sc_lost_at S d hd0 hdn ha hb he).trans hdM
  obtain ⟨x,hx⟩ := sc_lost_average S M hav
  refine ⟨sc_lift S x, ?_, Finset.card_image_le.trans hS.le, sc_lift_sidon S hsid x, hx⟩
  intro i hi
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_range.mpr (ZMod.val_lt _)

-- Dilation by eight enforces the required short-difference bound.
theorem sc_scale (A : Finset ℕ) (m L H : ℕ) (hA : A ⊆ Finset.range m)
    (hs : scSid A) (hl : 8*m ≤ L) :
    let X := A.image (fun a => 8*a+1)
    X ⊆ Finset.Icc 1 L ∧ scSid X ∧ (8 * (∑ t ∈ scD X, (H - t)) ≤ H^2) ∧
      (∀ d ∈ scD A, 8*d ∈ scD X) := by
  intro X
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp (hA ha)
    exact Finset.mem_Icc.mpr (by omega)
  · intro a ha b hb c hc d hd hab hcd he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨l, hl', rfl⟩ := Finset.mem_image.mp hd
    have := hs i hi j hj k hk l hl' (by omega) (by omega) (by omega)
    omega
  · let T := (scD X).filter (fun t => t ≤ H)
    have hsub : T ⊆ (Finset.Icc 1 (H / 8)).image (fun t => 8*t) := by
      intro t ht
      obtain ⟨ht', hlt⟩ := Finset.mem_filter.mp ht
      obtain ⟨⟨a,b⟩, hp, he⟩ := Finset.mem_image.mp ht'
      obtain ⟨hp', hab⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp'
      change a ∈ X at ha
      change b ∈ X at hb
      change a < b at hab
      change b - a = t at he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨j-i, Finset.mem_Icc.mpr (by omega), by omega⟩
    have hc : T.card ≤ H / 8 := by
      have h := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Nat.card_Icc] at h
      omega
    have he : (∑ t ∈ scD X, (H - t)) = ∑ t ∈ T, (H - t) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro t ht hn
      have hlt : ¬ t ≤ H := fun h => hn (Finset.mem_filter.mpr ⟨ht,h⟩)
      omega
    rw [he]
    have hsum : (∑ t ∈ T, (H-t)) ≤ T.card * H := by
      have h := T.sum_le_card_nsmul (fun t => H-t) H
        (fun _ _ => Nat.sub_le _ _)
      rw [nsmul_eq_mul] at h
      exact h
    calc
      _ ≤ 8 * (T.card * H) := Nat.mul_le_mul_left _ hsum
      _ = 8 * T.card * H := (Nat.mul_assoc _ _ _).symm
      _ ≤ H * H := Nat.mul_le_mul_right H (by omega)
      _ = H^2 := (sq H).symm
  · intro d hd
    obtain ⟨⟨a,b⟩, hp, he⟩ := Finset.mem_image.mp hd
    obtain ⟨hp', hab⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp'
    change a < b at hab
    change b - a = d at he
    refine Finset.mem_image.mpr ⟨(8*a+1, 8*b+1), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩,
        Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩, ?_⟩, ?_⟩
    · change 8*a+1 < 8*b+1
      omega
    · change 8*b+1 - (8*a+1) = 8*d
      omega

-- Pairs in the same interval and residue class yield distinct short multiples of eight.
theorem sc_bucket (B : Finset ℕ) (L M R : ℕ) (hM : 0 < M) (hL : L ≤ M*R)
    (hB : B ⊆ Finset.Ioc (3*L) (4*L)) (hb : scSid B) :
    B.card ^ 2 ≤ (8*R) * (B.card + 2 * ((Finset.Icc 1 M).filter (fun d => 8*d ∈ scD B)).card) := by
  let f := fun b : ℕ => (b % 8, (b - 3*L - 1) / M)
  let J := Finset.range 8 ×ˢ Finset.range R
  let F := fun j => B.filter (fun b => f b = j)
  have hf : Set.MapsTo f (B : Set ℕ) J := by
    intro b hb'
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (hB hb')
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 8)),
      Finset.mem_range.mpr ?_⟩
    change (b - 3*L - 1) / M < R
    rw [Nat.div_lt_iff_lt_mul hM, mul_comm R M]
    omega
  let P := (B ×ˢ B).filter (fun z => f z.1 = f z.2)
  have hP : P.card = ∑ j ∈ J, (F j).card ^ 2 := by
    have hpf : Set.MapsTo (fun z : ℕ × ℕ => f z.1) (P : Set (ℕ × ℕ)) J :=
      fun _ hz => hf (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
    rw [Finset.card_eq_sum_card_fiberwise hpf]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have he : P.filter (fun z => f z.1 = j) = F j ×ˢ F j := by
      ext ⟨a,b⟩
      simp only [P, F, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨ha,hb'⟩,he⟩,hj⟩
        exact ⟨⟨ha,hj⟩, hb', he.symm.trans hj⟩
      · rintro ⟨⟨ha,hj⟩, hb', hk⟩
        exact ⟨⟨⟨ha,hb'⟩,hj.trans hk.symm⟩,hj⟩
    rw [he, Finset.card_product, sq]
  have hcs : B.card ^ 2 ≤ (8*R) * P.card := by
    have hsum : B.card = ∑ j ∈ J, (F j).card := Finset.card_eq_sum_card_fiberwise hf
    rw [hsum, hP]
    simpa [J] using Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℕ)) (fun j => (F j).card)
  let Q := P.filter (fun z => z.1 < z.2)
  let D := (Finset.Icc 1 M).filter (fun d => 8*d ∈ scD B)
  have hq (a b : ℕ) (h : (a,b) ∈ Q) :
      a ∈ B ∧ b ∈ B ∧ a < b ∧ b - a ≤ M ∧ 8 * ((b - a) / 8) = b - a := by
    obtain ⟨hab, hab'⟩ := Finset.mem_filter.mp h
    obtain ⟨hab, he⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha,hb'⟩ := Finset.mem_product.mp hab
    have ha' := (Finset.mem_Ioc.mp (hB ha)).1
    have he1 : a % 8 = b % 8 := congrArg Prod.fst he
    have he2 : (a-3*L-1)/M = (b-3*L-1)/M := congrArg Prod.snd he
    refine ⟨ha, hb', hab', ?_, ?_⟩
    · have h1 := Nat.mod_add_div (a-3*L-1) M
      have h2 := Nat.mod_add_div (b-3*L-1) M
      have h3 := Nat.mod_lt (b-3*L-1) hM
      rw [he2] at h1
      omega
    · omega
  have hQ : Q.card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun z : ℕ × ℕ => (z.2 - z.1) / 8)
    · rintro ⟨a,b⟩ h
      obtain ⟨ha,hb',hab,hbound,he⟩ := hq a b h
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩
      · change 1 ≤ (b-a)/8 ∧ (b-a)/8 ≤ M
        omega
      · change 8 * ((b-a)/8) ∈ scD B
        rw [he]
        exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ha,hb'⟩,hab⟩, rfl⟩
    · rintro ⟨a,b⟩ h ⟨c,d⟩ h' he
      obtain ⟨ha,hb',hab,_,h1⟩ := hq a b h
      obtain ⟨hc,hd,hcd,_,h2⟩ := hq c d h'
      change (b-a)/8 = (d-c)/8 at he
      obtain ⟨rfl,rfl⟩ := hb a ha b hb' c hc d hd hab hcd (by omega)
      rfl
  let Δ := B.image (fun b => (b,b))
  have hsub : P ⊆ Δ ∪ (Q ∪ Q.image Prod.swap) := by
    rintro ⟨a,b⟩ h
    obtain ⟨hab,he⟩ := Finset.mem_filter.mp h
    obtain ⟨ha,hb'⟩ := Finset.mem_product.mp hab
    rcases lt_trichotomy a b with hl | rfl | hg
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,ha,rfl⟩)
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(b,a), Finset.mem_filter.mpr ⟨?_,hg⟩,rfl⟩))
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb',ha⟩,he.symm⟩
  refine hcs.trans (Nat.mul_le_mul_left _ ?_)
  apply (Finset.card_le_card hsub).trans
  apply (Finset.card_union_le _ _).trans
  refine Nat.add_le_add Finset.card_image_le ?_
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hQ (Finset.card_image_le.trans hQ))

private theorem sc_growth (n : ℕ) (hn : 8 ≤ n) : 12 * n + 1 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

private theorem sc_overlap (A B X : Finset ℕ) (M : ℕ)
    (hx : ∀ d ∈ scD A, 8*d ∈ scD X) :
    ((Finset.Icc 1 M).filter (fun d => 8*d ∈ scD B)).card ≤
      ((Finset.Icc 1 M) \ scD A).card + (scD X ∩ scD B).card := by
  let F := (Finset.Icc 1 M).filter (fun d => 8*d ∈ scD B)
  let Y := F ∩ scD A
  have hi : Y.image (fun d => 8*d) ⊆ scD X ∩ scD B := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hm,ha⟩ := Finset.mem_inter.mp hd
    exact Finset.mem_inter.mpr ⟨hx d ha, (Finset.mem_filter.mp hm).2⟩
  have hy : Y.card ≤ (scD X ∩ scD B).card := by
    have h := Finset.card_le_card hi
    rw [Finset.card_image_of_injective _ (by intro a b hab; change 8*a = 8*b at hab; omega)] at h
    exact h
  have hsub : F ⊆ ((Finset.Icc 1 M) \ scD A) ∪ Y := by
    intro d hd
    by_cases ha : d ∈ scD A
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hd,ha⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hd).1,ha⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left hy _))

private theorem sc_force (C R k hit : ℕ) (hr : 24 + 16*C < R) (hk : R^11 ≤ k)
    (hbound : k^2 ≤ (8*R^10) * (k + 2 * hit)) (hupper : hit ≤ k + C*k) : False := by
  have hR : 0 < R := by omega
  have hkp : 0 < k := lt_of_lt_of_le (by positivity) hk
  have h : (8*R^10) * (k + 2*(k + C*k)) < k^2 := by
    calc
      _ = (24 + 16*C) * R^10 * k := by ring
      _ < R * R^10 * k := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right hr (by positivity)) hkp
      _ = R^11 * k := by ring
      _ ≤ k^2 := by rw [pow_two]; exact Nat.mul_le_mul_right k hk
  exact (not_lt_of_ge (hbound.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hupper) _)))) h


theorem Conjectures.Cuts.Refute1ca849535674179b8548eab1 : ¬ (by
  classical
  exact
    let sid := fun S : Finset ℕ =>
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
        b - a = d - c → a = c ∧ b = d
    let D := fun S : Finset ℕ =>
      (S ×ˢ S).filter (fun p => p.1 < p.2) |>.image (fun p => p.2 - p.1)
    ∃ C j₀ : ℕ, 0 < C ∧ ∀ j : ℕ, j₀ ≤ j →
      let L := 4 ^ j
      let k := 2 ^ j / (j + 1)
      let H := k ^ 2 / 4
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 L → sid A → A.card ≤ k →
      8 * (∑ t ∈ D A, (H - t)) ≤ H ^ 2 →
      ∃ B : Finset ℕ, B ⊆ Finset.Ioc (3 * L) (4 * L) ∧ sid B ∧
        B.card = k ∧ (D A ∩ D B).card ≤ C * k) := by

  intro h
  obtain ⟨C, j₀, _, h⟩ := h
  -- These scales give k at least R^11 and at most R^8 missing short differences.
  let n := 25 + 16*C + j₀
  let R := 2^n
  let j := 12*n
  let k := 2^j / (j+1)
  let L := 4^j
  let q := R^10
  let m := q^2+q+1
  let M := R^14
  have hn : 8 ≤ n := by unfold n; omega
  have hr : 12*n + 1 ≤ R := sc_growth n hn
  have hlarge : 24 + 16*C < R := by unfold n at hr; omega
  have hR : 24 ≤ R := by omega
  have hR1 : 1 ≤ R := by omega
  have hL : L = R^24 := by
    unfold L j R
    rw [show 4 = (2:ℕ)^2 by norm_num, ← pow_mul, ← pow_mul]
    congr 1
    omega
  have hk : R^11 ≤ k := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos j)).mpr
    calc
      _ ≤ R^11 * R := Nat.mul_le_mul_left _ hr
      _ = 2^j := by unfold R j; rw [← pow_succ, ← pow_mul]; congr 1; omega
  have hq : 1 ≤ q := Nat.one_le_pow _ _ (by omega)
  have hqs : q+1 ≤ k := by
    apply le_trans _ hk
    rw [show (11:ℕ) = 10+1 from rfl, pow_succ]
    change q+1 ≤ q*R
    have := Nat.mul_le_mul_left q hR
    omega
  have hm : 8*m ≤ L := by
    have hqq : q ≤ q^2 := by rw [pow_two]; simpa using Nat.mul_le_mul_left q hq
    calc
      8*m ≤ 24*q^2 := by unfold m; omega
      _ ≤ R^4*q^2 := Nat.mul_le_mul_right _ (hR.trans (Nat.le_self_pow (by decide) _))
      _ = L := by rw [hL]; unfold q; ring
  have hM : M < m := by
    have h : M ≤ q^2 := by
      unfold M q
      rw [← pow_mul R 10 2]
      exact Nat.pow_le_pow_right hR1 (by decide : 14 ≤ 10*2)
    unfold m
    omega
  have hpp : ∃ p t : ℕ, p.Prime ∧ 1 ≤ t ∧ q = p^t := by
    refine ⟨2,n*10,Nat.prime_two,by omega,?_⟩
    unfold q R
    rw [pow_mul]
  obtain ⟨S,hS,hsid⟩ := Conjectures.Goldbach.R32SidonSinger q hpp
  obtain ⟨A,hA,hcard,hs,hloss⟩ := sc_rotate q M hM S hS hsid
  let X := A.image (fun a => 8*a+1)
  obtain ⟨hx,hxs,hshort,hmap⟩ := sc_scale A m L (k^2/4) hA hs hm
  have hxk : X.card ≤ k := Finset.card_image_le.trans (hcard.trans hqs)
  have hj : j₀ ≤ j := by unfold j n; omega
  obtain ⟨B,hB,hb,hbk,hcost⟩ := h j hj X hx hxs hxk hshort
  have hmiss : ((Finset.Icc 1 M) \ scD A).card ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m by unfold m; omega)
    refine hloss.trans ?_
    calc
      M^2 = q^2 * R^8 := by unfold M q; ring
      _ ≤ m * k := Nat.mul_le_mul (by unfold m; omega)
        ((Nat.pow_le_pow_right hR1 (by decide : 8 ≤ 11)).trans hk)
  have hl : L ≤ M * R^10 := by rw [hL]; unfold M; exact le_of_eq (by ring)
  have hpos : 0 < M := by unfold M; positivity
  have hcount := sc_bucket B L M (R^10) hpos hl hB hb
  change B.card = k at hbk
  rw [hbk] at hcount
  exact sc_force C R k _ hlarge hk hcount
    ((sc_overlap A B X M hmap).trans (Nat.add_le_add hmiss hcost))
