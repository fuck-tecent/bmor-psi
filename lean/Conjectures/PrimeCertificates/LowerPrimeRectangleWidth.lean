import Mathlib

/- The small-prime product bound below adapts Mathlib/NumberTheory/Bertrand.lean,
centralBinom_le_of_no_bertrand_prime (Patrick Stevens and Bolton Bailey,
Copyright (c) 2020 Patrick Stevens, Apache-2.0). We retain the primes in
[n, 2*n) and estimate their number by comparing exponents of two. -/

section
open Nat Finset

private theorem rectangle_binom {n : ℕ} (hn : 4 ≤ n) :
    centralBinom n ≤ (2*n) ^ sqrt (2*n) * 4 ^ (2*n/3) *
      (2*n) ^ ((Ico n (2*n)).filter Nat.Prime).card := by
  have hp : 0 < n := by omega
  let S := (range (2*n/3 + 1)).filter Nat.Prime
  let T := (Ico n (2*n)).filter Nat.Prime
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have hd : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro p hs ht
    have hs' := mem_range.mp (mem_filter.mp hs).1
    have ht' := mem_Ico.mp (mem_filter.mp ht).1
    omega
  have hprod : centralBinom n = (∏ p ∈ S, f p) * ∏ p ∈ T, f p := by
    rw [← prod_union hd, ← n.prod_pow_factorization_centralBinom]
    symm
    refine Finset.prod_subset ?_ ?_
    · intro p h
      rw [mem_range]
      rcases mem_union.mp h with h | h
      · have := mem_range.mp (mem_filter.mp h).1
        omega
      · have := mem_Ico.mp (mem_filter.mp h).1
        omega
    · intro p h ha
      rw [mem_range] at h
      dsimp only [f]
      by_cases hpr : p.Prime
      · have hne : p ≠ 2*n := by
          rintro rfl
          exact Nat.not_prime_mul (by decide) (by omega) hpr
        have hs : p ∉ S := fun hs => ha (mem_union.mpr (.inl hs))
        have ht : p ∉ T := fun ht => ha (mem_union.mpr (.inr ht))
        simp only [S, T, mem_filter, hpr, and_true, mem_range, mem_Ico] at hs ht
        rw [factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega : 2 < n)
          (by omega : p ≤ n) (by omega), pow_zero]
      · rw [factorization_eq_zero_of_not_prime _ hpr, pow_zero]
  rw [hprod]
  apply Nat.mul_le_mul
  · rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2*n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2*n)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos hp)
      have hc : (Icc 1 (sqrt (2*n))).card = sqrt (2*n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [prod_const]
      refine Nat.pow_le_pow_right (by omega) ((card_le_card fun x hx => ?_).trans hc.le)
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨(mem_filter.mp h₁).2.one_lt.le, h₂⟩
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine (Finset.prod_le_prod fun p h => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h₁, h₂⟩ := mem_filter.mp h
        refine (Nat.pow_le_pow_right (mem_filter.mp h₁).2.pos ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.mp h₂)
      refine Finset.prod_le_prod_of_subset_of_one_le (filter_subset _ _) ?_
      exact fun p hp _ => (mem_filter.mp hp).2.one_lt.le
  · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2*n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos hp)
    rw [prod_const]

private theorem rectangle_exponents {n m u k c : ℕ} (hn : 2^(2*m) = n)
    (h : 4^n < n*((2*n)^u*4^k*(2*n)^c)) :
    2*n < 2*m + ((2*m+1)*u + 2*k + (2*m+1)*c) := by
  have hn' : 2^(2*m+1) = 2*n := by rw [pow_succ, hn, Nat.mul_comm]
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul 2 2 n, pow_add 2 (2*m), pow_add 2 ((2*m+1)*u + 2*k),
    pow_add 2 ((2*m+1)*u), pow_mul 2 (2*m+1) u, pow_mul 2 2 k,
    pow_mul 2 (2*m+1) c, hn', hn]
  exact h

theorem rectangle_primes :
    ∃ D : ℕ, 0 < D ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let H := (2:ℕ)^m
      H*H ≤ (D*m)*((Finset.Ico (H*H) (2*(H*H))).filter Nat.Prime).card := by
  refine ⟨9, by decide, 10, ?_⟩
  intro m hm H
  let n := H*H
  let c := ((Ico n (2*n)).filter Nat.Prime).card
  change n ≤ (9*m)*c
  have hH : 24*m ≤ H := by
    unfold H
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  have hn : 4 ≤ n := by
    have h2 : 2 ≤ H := by omega
    exact Nat.mul_le_mul h2 h2
  have hn' : 2^(2*m) = n := by
    rw [two_mul, pow_add]
  have he : 2*n < 2*m + ((2*m+1)*sqrt (2*n) + 2*(2*n/3) + (2*m+1)*c) :=
    rectangle_exponents hn' ((Nat.four_pow_lt_mul_centralBinom n hn).trans_le
      (Nat.mul_le_mul_left _ (rectangle_binom hn)))
  have hs : sqrt (2*n) ≤ 2*H := by
    refine (Nat.sqrt_le_sqrt ?_).trans_eq (Nat.sqrt_eq (2*H))
    unfold n
    nlinarith
  have hsmall : 3 * (2*m + (2*m+1)*sqrt (2*n)) ≤ n := by
    calc
      _ ≤ 3 * (2*m + (3*m)*(2*H)) := by
        gcongr
        omega
      _ ≤ (24*m)*H := by nlinarith only [Nat.mul_le_mul_left m (show 1 ≤ H by omega)]
      _ ≤ n := Nat.mul_le_mul_right H hH
  have hc : 3*((2*m+1)*c) ≤ (9*m)*c := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right c (by omega)
  omega

end

section
open Finset

private theorem rect_size_aux (n : ℕ) (hn : 19 ≤ n) :
    12 * (n+1)^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ (2:ℕ) n]
    nlinarith only [ih, Nat.mul_le_mul_right n hn, hn]

theorem rect_param (h : ∃ D : ℕ, 0 < D ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
    let H := (2:ℕ)^m
    H*H ≤ (D*m)*((Finset.Ico (H*H) (2*(H*H))).filter Nat.Prime).card) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀,
      let H := (2:ℕ)^m
      let k := m/(6*m.size)
      ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) ∧ P.card = k ∧
        (∏ p ∈ P, p) ≤ H ∧
        H*H*4 ≤ 2^k * ((Finset.Ico (H*H) (2*(H*H))).filter Nat.Prime).card := by
  obtain ⟨D,hD,m₀,hpr⟩ := h
  let t := max 20 (max D m₀)
  refine ⟨max (4*D) (2^t), by omega, ?_⟩
  intro m hm H k
  let s := m.size
  have hbase : t < s := Nat.lt_size.mpr ((le_max_right _ _).trans hm)
  have h20 : 20 ≤ s := by dsimp only [t] at hbase; omega
  have hkD : D ≤ s := by dsimp only [t] at hbase; omega
  have hs₀ : m₀ ≤ s := by dsimp only [t] at hbase; omega
  have hsq : 12*s^2 ≤ m := by
    have hx := rect_size_aux (s-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hx
    exact hx.trans (Nat.lt_size.mp (show s-1 < s by omega))
  have hds : D*s ≤ m := calc
    D*s ≤ s*s := Nat.mul_le_mul_right _ hkD
    _ ≤ m := by rw [← pow_two]; omega
  have hsm : s ≤ m := (Nat.le_mul_of_pos_left s hD).trans hds
  have hk : 2*s ≤ k := by
    apply (Nat.le_div_iff_mul_le (show 0 < 6*s by omega)).mpr
    convert hsq using 1
    ring
  have hu : m ≤ 2^s := (Nat.lt_size_self _).le
  let U := (2:ℕ)^s
  let S := (Ico (U*U) (2*(U*U))).filter Nat.Prime
  have hc : m ≤ S.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < D*s by positivity)
    exact (Nat.mul_le_mul_right m hds).trans ((Nat.mul_le_mul hu hu).trans (hpr s hs₀))
  obtain ⟨P,hP,hcP⟩ := exists_subset_card_eq ((Nat.div_le_self m (6*s)).trans hc)
  refine ⟨P, ?_, hcP, ?_, ?_⟩
  · intro p hp
    obtain ⟨hx,hprime⟩ := mem_filter.mp (hP hp)
    have hm4 : 4 ≤ m := by omega
    have h4 : 4 ≤ U := hm4.trans hu
    exact ⟨hprime, lt_of_lt_of_le (by nlinarith only [h4] : 2 < U*U) (mem_Ico.mp hx).1⟩
  · have hle (p : ℕ) (hp : p ∈ P) : p ≤ 2*(U*U) :=
      (mem_Ico.mp (mem_filter.mp (hP hp)).1).2.le
    refine (Finset.prod_le_prod hle).trans ?_
    rw [prod_const, hcP]
    have he : 2*(U*U) = 2^(s+s+1) := by rw [pow_succ, pow_add, mul_comm]
    rw [he, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.mul_le_mul_right _ (show s+s+1 ≤ 6*s by omega)).trans (Nat.mul_div_le _ _)
  · have hpow : (D*m)*4 ≤ 2^k := by
      calc
        _ = 4*D*m := by ring
        _ ≤ m*m := Nat.mul_le_mul_right _ ((le_max_left _ _).trans hm)
        _ ≤ 2^s * 2^s := Nat.mul_le_mul hu hu
        _ = 2^(2*s) := by rw [two_mul, pow_add]
        _ ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    refine (Nat.mul_le_mul_right 4 (hpr m (hs₀.trans hsm))).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ hpow

end


-- Each odd prime separates row and column residues of a prime rectangle.
-- Pack a coordinate by its quotient in the interval and its residues.
namespace PrimeRect
open Finset

theorem glue (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p) {x y : ℕ}
    (h : ∀ p ∈ P, x ≡ y [MOD p]) : x ≡ y [MOD ∏ p ∈ P, p] := by
  induction P using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert a s ha ih =>
    have sub : s ⊆ insert a s := subset_insert _ _
    have hc : a.Coprime (∏ p ∈ s, p) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro p hp'
      exact (Nat.coprime_primes (hp a (mem_insert_self _ _)).1 (hp p (sub hp')).1).mpr
        (by rintro rfl; contradiction)
    rw [prod_insert ha, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨h a (mem_insert_self _ _), ih (fun p h' => hp p (sub h')) (fun p h' => h p (sub h'))⟩

theorem pack (P S : Finset ℕ) (L H : ℕ) (f : ℕ → ℕ → ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (hs : ∀ a ∈ S, L ≤ a ∧ a < L + H)
    (hf : ∀ p ∈ P, ∀ a b, f p a = f p b → a ≡ b [MOD p]) :
    S.card * (∏ p ∈ P, p) ≤ 2 * H * ∏ p ∈ P, (S.image (f p)).card
    ∨ H < ∏ p ∈ P, p := by
  let Q := ∏ p ∈ P, p
  by_cases hq : H < Q
  · exact Or.inr hq
  left
  have hQ : 0 < Q := prod_pos (fun p h => (hp p h).1.pos)
  let C := fun p : ↥P => S.image (f p)
  let enc (a : ↥S) : Fin (H / Q + 1) × ((p : ↥P) → ↥(C p)) :=
    (⟨(a.val - L) / Q, Nat.lt_succ_of_le (Nat.div_le_div_right (by
      have := hs _ a.2
      omega))⟩, fun p => ⟨f p a,mem_image_of_mem _ a.2⟩)
  have hinj : Function.Injective enc := by
    intro a b he
    have hdiv : (a.val-L) / Q = (b.val-L) / Q := congrArg Fin.val (congrArg Prod.fst he)
    have hg : a.val ≡ b.val [MOD Q] :=
      glue P hp (fun p h => hf p h _ _ (congrArg Subtype.val
        (congrFun (congrArg Prod.snd he) (⟨p,h⟩ : ↥P))))
    have ha := (hs _ a.2).1
    have hb := (hs _ b.2).1
    have hu : (a.val-L) % Q = (b.val-L) % Q :=
      Nat.ModEq.add_left_cancel (Nat.ModEq.refl L)
        (by simpa only [Nat.add_sub_of_le ha, Nat.add_sub_of_le hb] using hg)
    have hx := Nat.mod_add_div (a.val-L) Q
    rw [hu,hdiv,Nat.mod_add_div] at hx
    exact Subtype.ext (by omega)
  have hn := Fintype.card_le_of_injective enc hinj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_pi,C] at hn

  have hlen : (H / Q + 1) * Q ≤ 2 * H := by
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self H Q
    omega
  let V := ∏ p ∈ P, (S.image (f p)).card
  have hv : (∏ p : ↥P, (S.image (f p)).card) = V := prod_attach P (fun p => (S.image (f p)).card)
  rw [hv] at hn
  calc
    _ ≤ ((H / Q + 1) * V) * Q := Nat.mul_le_mul_right _ hn
    _ = (H / Q + 1) * Q * V := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hlen

def negR (p y : ℕ) := (p - y % p) % p

theorem negR_add (p y : ℕ) (hp : 0 < p) : negR p y + y ≡ 0 [MOD p] := by
  have hh := (Nat.mod_modEq (p-y % p) p).add (Nat.mod_modEq y p).symm
  rw [Nat.sub_add_cancel (Nat.mod_lt y hp).le] at hh
  exact hh.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)

theorem area (m : ℕ) (P A B : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (H : ℕ) (hH : H = 2^m) (hh : 2 ≤ H) (hq : (∏ p ∈ P, p) ≤ H)
    (ha : ∀ x ∈ A, H ≤ x ∧ x < 2*H)
    (hb : ∀ y ∈ B, y < H)
    (h : ∀ x ∈ A, ∀ y ∈ B, (x*H+y).Prime) :
    A.card * B.card * 4^P.card ≤ 4 * H * H := by
  let f := fun p x : ℕ => (x*H) % p
  let a := fun p => (A.image (f p)).card
  let b := fun p => (B.image (negR p)).card
  have hs (p) (hP : p ∈ P) : 4 * a p * b p ≤ p^2 := by
    have pr := (hp p hP).1
    have hd : Disjoint (A.image (f p)) (B.image (negR p)) := by
      rw [Finset.disjoint_left]
      intro z hx hy
      obtain ⟨x,hxm,rfl⟩ := mem_image.mp hx
      obtain ⟨y,hym,he⟩ := mem_image.mp hy
      have hd := negR_add p y pr.pos
      rw [he] at hd
      have dv : p ∣ x*H+y :=
        Nat.modEq_zero_iff_dvd.mp (((Nat.mod_modEq (x*H) p).symm.add (Nat.ModEq.refl y)).trans hd)
      have heq := (Nat.prime_dvd_prime_iff_eq pr (h x hxm y hym)).mp dv
      have l : p ≤ H :=
        (Nat.le_of_dvd (prod_pos fun q hq' => (hp q hq').1.pos) (dvd_prod_of_mem (fun q => q) hP)).trans hq
      have hm := Nat.mul_le_mul_right H (ha x hxm).1
      nlinarith
    have hsub : (A.image (f p) ∪ B.image (negR p)) ⊆ range p := by
      intro z hz
      apply mem_range.mpr
      rcases mem_union.mp hz with hl|hr
      · obtain ⟨x,_,rfl⟩ := mem_image.mp hl
        exact Nat.mod_lt _ pr.pos
      · obtain ⟨y,_,rfl⟩ := mem_image.mp hr
        exact Nat.mod_lt _ pr.pos
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hd,card_range] at hc
    change a p + b p ≤ p at hc
    nlinarith [sq_nonneg ((a p : ℤ) - (b p : ℤ)), Nat.pow_le_pow_left hc 2]
  have hprod := Finset.prod_le_prod hs
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_pow] at hprod
  have hA := (pack P A H H f hp (by simpa [two_mul] using ha) (by
    intro p hP x y he
    have hc : p.Coprime H := by
      rw [hH]
      exact (((hp p hP).1.coprime_iff_not_dvd.mpr (fun hd =>
        (hp p hP).2.not_ge (Nat.le_of_dvd (by decide : 0 < (2:ℕ)) hd))).pow_right m)
    exact Nat.ModEq.cancel_right_of_coprime hc he)).resolve_right (not_lt.mpr hq)
  have hB := (pack P B 0 H negR hp (by simpa using hb) (by
    intro p hP x y he
    have eq := (negR_add p x (hp p hP).1.pos).trans (negR_add p y (hp p hP).1.pos).symm
    rw [he] at eq
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) eq)).resolve_right (not_lt.mpr hq)
  let Q := ∏ p ∈ P, p
  have pos : 0 < Q := prod_pos fun p hP => (hp p hP).1.pos
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos 2)
  calc
    _ = (A.card*Q) * (B.card*Q) * 4^P.card := by ring
    _ ≤ (2*H * ∏ p ∈ P, a p) * (2*H * ∏ p ∈ P, b p) * 4^P.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hA hB)
    _ = (4*H*H) * (4^P.card * (∏ p ∈ P, a p) * ∏ p ∈ P, b p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hprod
end PrimeRect

theorem Conjectures.PrimeCertificates.LowerPrimeRectangleWidth : (by
  classical
  exact
    ∃ C m₀ : ℕ, 0 < C ∧ 1 ≤ m₀ ∧ ∀ m ≥ m₀,
      let H := (2 : ℕ)^m
      ∀ (W : ℕ) (A B : Fin W → Finset ℕ),
        (∀ x ∈ Finset.Ico H (2*H), ∀ y ∈ Finset.range H,
          ((x*H+y).Prime = (∃ i : Fin W, x ∈ A i ∧ y ∈ B i))) →
        2^(m / (C*m.size)) ≤ W) := by
  classical
  obtain ⟨m₀,hm₀,step⟩ := rect_param rectangle_primes
  refine ⟨6,m₀,by decide,hm₀,?_⟩
  intro m hm H W A B cover
  let k := m / (6*m.size)
  have hh : 2 ≤ H := by
    change 2 ≤ (2:ℕ)^m
    exact le_self_pow₀ (by decide) (by omega)
  have hp : 0 < H := by omega
  obtain ⟨P,hP,hk,hq,hd⟩ := step m hm
  let U := (Finset.Ico (H*H) (2*(H*H))).filter Nat.Prime
  let X := fun i => (A i).filter (fun x => H ≤ x ∧ x < 2*H)
  let Y := fun i => (B i).filter (fun y => y < H)
  let R := fun i => X i ×ˢ Y i
  have harea (i : Fin W) : (R i).card * 4^k ≤ 4 * H * H := by
    have hX (x) (hx : x ∈ X i) := (Finset.mem_filter.mp hx).2
    have hY (y) (hy : y ∈ Y i) := (Finset.mem_filter.mp hy).2
    unfold R
    rw [Finset.card_product, ← show P.card = k from hk]
    refine PrimeRect.area m P _ _ hP H rfl hh hq hX hY ?_
    intro x hx y hy
    exact (cover _ (Finset.mem_Ico.mpr (hX x hx)) _ (Finset.mem_range.mpr (hY y hy))).mpr
      ⟨i,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hy).1⟩
  have hcount : U.card ≤ ∑ i, (R i).card := by
    refine le_trans ?_ (Finset.card_biUnion_le (s := Finset.univ) (t := R))
    apply Finset.card_le_card_of_injOn (fun n => (n / H, n % H))
    · intro n hn
      obtain ⟨hn,hprime⟩ := Finset.mem_filter.mp hn
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
      have hx : H ≤ n / H ∧ n / H < 2 * H :=
        ⟨(Nat.le_div_iff_mul_le hp).mpr hl, (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [mul_assoc])⟩
      have hy := Nat.mod_lt n hp
      obtain ⟨i,hA,hB⟩ := (cover _ (Finset.mem_Ico.mpr hx) _ (Finset.mem_range.mpr hy)).mp
        (by rwa [Nat.div_add_mod'] )
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hA,hx⟩, Finset.mem_filter.mpr ⟨hB,hy⟩⟩⟩
    · intro a _ b _ hab
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj hab
      simpa only [h₁,h₂,Nat.div_add_mod] using (Nat.div_add_mod a H).symm
  have htotal : U.card * 4^k ≤ W * (4*H*H) := calc
    _ ≤ (∑ i, (R i).card) * 4^k := Nat.mul_le_mul_right _ hcount
    _ = ∑ i, (R i).card * 4^k := Finset.sum_mul _ _ _
    _ ≤ ∑ _i : Fin W, 4 * H * H := Finset.sum_le_sum fun i _ => harea i
    _ = _ := by simp
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 4*H*H)
  calc
    _ = 2^k * (H*H*4) := by ring
    _ ≤ 2^k * (2^k * U.card) := Nat.mul_le_mul_left _ hd
    _ = U.card * 4^k := by
      rw [← mul_assoc, ← mul_pow]
      exact mul_comm _ _
    _ ≤ _ := htotal
