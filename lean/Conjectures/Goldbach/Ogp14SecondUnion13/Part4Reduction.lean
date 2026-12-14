import Conjectures.Goldbach.Ogp14SecondUnion13.Part4Kummer

-- Adapted for the second curve from Ogp14FirstUnion13.Part4Reduction at 25b08373e.

open Finset Artin Artin.Actions ArtinLines Artin.DivisionAux
open OAI.NumberTheory.Transcendence Arith Local
open scoped Classical
noncomputable section
namespace SecondUnion.Small

lemma semistable_model (p : ℕ) [Fact p.Prime] : (red p).Δ ≠ 0 ∨ (red p).c₄ ≠ 0 := by
  have hc : W.c₄ = 66576 := by
    norm_num [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  change (W.map _).Δ ≠ 0 ∨ (W.map _).c₄ ≠ 0
  rw [WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, discriminant,hc]
  change (↑(-1829517077483 : ℤ) : ZMod p) ≠ 0 ∨ (↑(66576 : ℤ) : ZMod p) ≠ 0
  rw [Ne,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_contra! h
  have hh := Int.dvd_gcd h.1 h.2
  norm_num at hh
  exact (Fact.out : Nat.Prime p).ne_one hh

lemma bad_prime : Nat.Prime 3527 := by norm_num

-- Lucas certificate following skayla's RedAbundancyDivisorDataObstruction.
set_option maxHeartbeats 2000000 in
lemma other_prime : Nat.Prime 518717629 := by
  apply lucas_primality _ 10
  · change (10 : ZMod 518717629) ^ (518717628 : ℕ) = 1
    reduce_mod_char
  intro l hl hd
  change l ∣ 2 * (2 * (3 * (3 * (3 * (11 * (13 * 33587)))))) at hd
  simp only [hl.dvd_mul, Nat.prime_dvd_prime_iff_eq hl Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hl Nat.prime_three,
    Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 33587)] at hd
  have cases : l = 2 ∨ l = 3 ∨ l = 11 ∨ l = 13 ∨ l = 33587 := by tauto
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · change (10 : ZMod 518717629) ^ (259358814 : ℕ) ≠ 1
    reduce_mod_char
    decide
  · change (10 : ZMod 518717629) ^ (172905876 : ℕ) ≠ 1
    reduce_mod_char
    decide
  · change (10 : ZMod 518717629) ^ (47156148 : ℕ) ≠ 1
    reduce_mod_char
    decide
  · change (10 : ZMod 518717629) ^ (39901356 : ℕ) ≠ 1
    reduce_mod_char
    decide
  · change (10 : ZMod 518717629) ^ (15444 : ℕ) ≠ 1
    reduce_mod_char
    decide

lemma bad_unique (p : ℕ) [Fact p.Prime] : (red p).Δ = 0 ↔ p = 3527 ∨ p = 518717629 := by
  change (W.map _).Δ = 0 ↔ _
  rw [WeierstrassCurve.map_Δ,discriminant]
  change (↑(-1829517077483 : ℤ) : ZMod p) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg,
    ← Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) bad_prime,
    ← Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) other_prime,
    ← (Fact.out : p.Prime).dvd_mul]
  exact_mod_cast (Int.natCast_dvd_natCast (m := p) (n := 1829517077483))

lemma small_good (p : ℕ) [Fact p.Prime] (hp : p ≤ 3001) : (red p).Δ ≠ 0 :=
  mt (bad_unique p).mp (by omega)

lemma good_reduction_small {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3 ∨ p = 5) :
    (red p).Δ ≠ 0 := by
  exact small_good p (by omega)

open WeierstrassCurve Affine in
lemma point_count (p : ℕ) [Fact p.Prime] (hd : (red p).Δ ≠ 0) :
    Nat.card (Pt p) =
    (univ.filter fun z : ZMod p × ZMod p =>
      z.2^2 + z.2 = z.1^3 - 1387*z.1 + 68046).card + 1 := by
  let f (z : ZMod p × ZMod p) := z.2^2 + z.2 = z.1^3 - 1387*z.1 + 68046
  have he (x y : ZMod p) : f (x,y) ↔ (red p).Nonsingular x y := by
    rw [← equation_iff_nonsingular_of_Δ_ne_zero hd,equation_iff]
    simp [red, W, WeierstrassCurve.map, WeierstrassCurve.toAffine,f,sub_eq_add_neg]
  let e : Option {z // f z} ≃ Pt p :=
    { toFun := fun x => match x with
        | none => 0
        | some z => Point.some z.val.1 z.val.2 ((he _ _).mp z.property)
      invFun := fun x => match x with
        | .zero => none
        | .some a b h => some ⟨(a,b),(he _ _).mpr h⟩
      left_inv := by rintro (_|⟨⟨x,y⟩,h⟩) <;> rfl
      right_inv := by rintro (_|⟨x,y,h⟩) <;> rfl }
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_subtype]

lemma count_two : Nat.card (Pt 2) = 5 := by
  rw [point_count 2 (good_reduction_small (.inl rfl))]
  decide

lemma count_three : Nat.card (Pt 3) = 7 := by
  rw [point_count 3 (good_reduction_small (.inr (.inl rfl)))]
  decide

lemma count_five : Nat.card (Pt 5) = 10 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [point_count 5 (good_reduction_small (.inr (.inr rfl)))]
  decide

variable {P : Fin 6 → E.Point}

lemma fixed_card {l : Nat.Primes} (d : Division (W := W) P l)
    (p : Nat.Primes) (hd : (red p.val).Δ ≠ 0) (hl : ¬ p.val ∣ l.val) :
    Nat.card {x // d.g (Prime.PIT.Cyclic.F p) x = x} =
    Nat.card (Tor (Pt p.val) l.val) := by
  let : (Rational W).IsElliptic := curve_elliptic
  let ι := Prime.PIT.Cyclic.emb p
  let s := Prime.PIT.Cyclic.g p
  let σ := Prime.PIT.Cyclic.F p
  have hs : IsGeoFrob s p.val := (exists_geoFrob p.val).choose_spec
  obtain ⟨R⟩ := red_exists (W := W) hd
  obtain ⟨e,he⟩ := specialized_basis (W := W) P d R ι hd hl
  let j := incl W p.val
  have hj : Function.Injective j := extend_inj W _
  have heq (x : V l.val) : (e (d.g σ x)).val = residueAct W s (e x).val := by
    rw [he,he,← d.onTorsion]
    exact equivariant R ι s _
  let f : Tor (Pt p.val) l.val → Tor (X W p.val) l.val := fun z =>
    ⟨j z.val,by
      change l.val • j z.val = 0
      rw [← map_nsmul,show l.val • z.val = 0 from z.property,map_zero]⟩
  let b : Tor (Pt p.val) l.val → {x // d.g σ x = x} := fun z =>
    ⟨e.symm (f z),by
      apply e.injective
      apply Subtype.ext
      rw [heq, e.apply_symm_apply]
      exact (fixed_pts s hs _).mpr ⟨z.val,rfl⟩⟩
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective b ⟨?_,?_⟩
  · intro u v h
    exact Subtype.ext (hj (congrArg Subtype.val (e.symm.injective (congrArg Subtype.val h))))
  · rintro ⟨x,hx⟩
    have hf := heq x
    rw [hx] at hf
    obtain ⟨z,hz⟩ := (fixed_pts s hs _).mp hf.symm
    have htor : l.val • z = 0 := by
      apply hj
      rw [map_nsmul,map_zero,show j z = _ from hz]
      exact (e x).property
    refine ⟨⟨z,htor⟩,Subtype.ext ?_⟩
    exact e.symm_apply_eq.mpr (Subtype.ext hz)


lemma no_fixed_aux {l : Nat.Primes} (d : Division (W := W) P l)
    (p : Nat.Primes) (hd : (red p.val).Δ ≠ 0) (hl : ¬ p.val ∣ l.val)
    (hc : ¬ l.val ∣ Nat.card (Pt p.val)) :
    ∀ x, d.g (Prime.PIT.Cyclic.F p) x = x → x = 0 := by
  have he : Nat.card (Tor (Pt p.val) l.val) = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨0,fun z => Subtype.ext ?_⟩
    have hh : l.val • z.val = 0 := z.property
    have h := addOrderOf_dvd_of_nsmul_eq_zero hh
    rcases (Nat.dvd_prime l.property).mp h with h1|h1
    · simpa [h1] using addOrderOf_nsmul_eq_zero z.val
    · exact (hc (h1 ▸ addOrderOf_dvd_natCard z.val)).elim
  have ht := (Nat.card_eq_one_iff_unique.mp ((fixed_card d p hd hl).trans he)).1
  intro x hx
  exact congrArg Subtype.val (ht.elim ⟨x,hx⟩ ⟨0,map_zero _⟩)

lemma no_fixed {l : Nat.Primes} (d : Division (W := W) P l) :
    ∃ σ : GQ, ∀ x, d.g σ x = x → x = 0 := by
  by_cases hl : l.val = 2 ∨ l.val = 5
  · let p : Nat.Primes := ⟨3,Nat.prime_three⟩
    refine ⟨Prime.PIT.Cyclic.F p,no_fixed_aux d p (good_reduction_small (.inr (.inl rfl))) ?_ ?_⟩
    · change ¬ 3 ∣ l.val
      rcases hl with h|h <;> rw [h] <;> decide
    · change ¬ l.val ∣ Nat.card (Pt 3)
      rw [count_three]
      rcases hl with h|h <;> rw [h] <;> decide
  · let p : Nat.Primes := ⟨2,Nat.prime_two⟩
    refine ⟨Prime.PIT.Cyclic.F p,no_fixed_aux d p (good_reduction_small (.inl rfl)) ?_ ?_⟩
    · exact fun h => hl (.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_two l.property).mp h).symm)
    · change ¬ l.val ∣ Nat.card (Pt 2)
      rw [count_two]
      exact fun h => hl (.inr ((Nat.prime_dvd_prime_iff_eq l.property (by decide)).mp h))

abbrev two : Nat.Primes := ⟨2,Nat.prime_two⟩

lemma transposition (d : Division (W := W) P two) :
    ∃ τ : GQ, (∃ x, x ≠ 0 ∧ d.g τ x = x) ∧ d.g τ ≠ AddEquiv.refl _ := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let p : Nat.Primes := ⟨5,by decide⟩
  let τ := Prime.PIT.Cyclic.F p
  let : Finite (Pt 5) := ptFinite 5
  have hc : Nat.card {x // d.g τ x = x} = Nat.card (Tor (Pt 5) 2) :=
    fixed_card d p (good_reduction_small (.inr (.inr rfl))) (by decide)
  refine ⟨τ,?_,?_⟩
  · by_contra! h
    have he : Nat.card {x // d.g τ x = x} = 1 :=
      Nat.card_eq_one_iff_exists.mpr ⟨⟨0,map_zero _⟩,fun z =>
        Subtype.ext (by_contra fun hz => h z.val hz z.property)⟩
    obtain ⟨z,hz⟩ := exists_prime_addOrderOf_dvd_card' (G := Pt 5) 2 (by rw [count_five]; decide)
    have ht : z ∈ Tor (Pt 5) 2 := by
      change (2:ℕ) • z = 0
      rw [← hz,addOrderOf_nsmul_eq_zero]
    have hh := (Nat.card_eq_one_iff_unique.mp (hc.symm.trans he)).1
    have hz' : z = 0 := congrArg Subtype.val (hh.elim ⟨z,ht⟩ 0)
    simp [hz'] at hz
  · intro he
    have hd := (Tor (Pt 5) 2).card_addSubgroup_dvd_card
    have h4 : Nat.card {x // d.g τ x = x} = 4 := by
      rw [he]
      change Nat.card {x : V 2 // x = x} = 4
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun x : V 2 => (rfl : x = x)))]
      simp [V]
    rw [← hc,h4,count_five] at hd
    exact (by decide : ¬ 4 ∣ 10) hd

lemma two_full (d : Division (W := W) P two) : Function.Surjective d.g := by
  obtain ⟨σ,hσ⟩ := no_fixed d
  obtain ⟨τ,⟨x,hx,he⟩,ht⟩ := transposition d
  have h1 : d.g 1 = AddEquiv.refl _ := by
    apply AddEquiv.ext
    intro y
    apply (d.g 1).injective
    change d.g 1 (d.g 1 y) = d.g 1 y
    rw [← d.lin, one_mul]
  have hne : d.g σ x ≠ x := fun h => hx (hσ _ h)
  have hne' : d.g σ (d.g σ x) ≠ x := by
    intro h
    have hn := hσ (x + d.g σ x) (by rw [map_add,h,add_comm])
    have ht : x + x = 0 := by
      exact (show ∀ z : V 2, z + z = 0 by decide) x
    exact hne (add_left_cancel (hn.trans ht.symm))
  let a : Fin 3 → GQ := ![1,σ,σ*σ]
  let b : Bool → GQ := fun u => if u then τ else 1
  have ha : Function.Injective (fun i => d.g (a i) x) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [a,d.lin,h1,hne,hne',Ne.symm hne,Ne.symm hne']
  have hb : Function.Injective (fun u => d.g (b u)) := by
    intro i j
    cases i <;> cases j <;> simp [b,h1,ht,Ne.symm ht]
  have hx' (u : Bool) : d.g (b u) x = x := by cases u <;> simp [b,h1,he]
  let f (z : Fin 3 × Bool) := d.g (a z.1 * b z.2)
  have hf : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    change d.g (a i * b u) = d.g (a j * b v) at h
    have hij := DFunLike.congr_fun h x
    rw [d.lin,d.lin,hx',hx'] at hij
    obtain rfl := ha hij
    have huv : u = v := hb (AddEquiv.ext fun y => (d.g (a i)).injective
      (by rw [← d.lin,← d.lin,h]))
    rw [huv]
  have hc : Nat.card (Fin 3 × Bool) = Nat.card (LocalCount.Aut 2) := by
    have h := LocalCount.aut_size (l := 2)
    norm_num [Artin188.A] at h
    norm_num
    exact_mod_cast h.symm
  intro g
  obtain ⟨z,hz⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩).2 g
  exact ⟨_,hz⟩


lemma two_only (D : Family (W := W) P) {S : Finset ℕ} (hp : Cutoff.primes S)
    (hs : ∀ l ∈ S, l = 2) : Function.Surjective (Kummer.lin D hp) := by
  intro a
  by_cases ht : S.Nonempty
  · obtain ⟨l,hl⟩ := ht
    obtain rfl := hs l hl
    obtain ⟨σ,hσ⟩ := two_full (D two) (a ⟨2,hl⟩)
    refine ⟨σ,?_⟩
    funext i
    obtain rfl : i = ⟨2,hl⟩ := Subtype.ext (hs _ i.property)
    exact hσ
  · exact ⟨1,funext fun i => (ht ⟨_,i.property⟩).elim⟩

end SecondUnion.Small
