import Mathlib

private theorem chen_cases (m z y : ℕ) (hm : 0 < m) (hy : m < y^3)
    (hrough : ∀ q : ℕ, q.Prime → q < z → ¬q ∣ m) (hlen : 2 < m.primeFactorsList.length) :
    (∃ a, a.Prime ∧ z ≤ a ∧ a < y ∧ a^2 ∣ m) ∨
    (∃ a b, a.Prime ∧ b.Prime ∧ z ≤ a ∧ z ≤ b ∧ a < y ∧ b < y ∧ a ≠ b ∧ a ∣ m ∧ b ∣ m) ∨
    (∃ a b c, a.Prime ∧ b.Prime ∧ c.Prime ∧ z ≤ a ∧ a < y ∧ y ≤ b ∧ b ≤ c ∧ a*b*c = m) := by
  have hp := Nat.prod_primeFactorsList hm.ne'
  have hs := (Nat.primeFactorsList_sorted m).pairwise
  have hall : ∀ q ∈ m.primeFactorsList, q.Prime := fun _ h => Nat.prime_of_mem_primeFactorsList h
  obtain ⟨a,b,c,l,he⟩ : ∃ a b c l, m.primeFactorsList = a::b::c::l := by
    cases h : m.primeFactorsList with
    | nil => simp [h] at hlen
    | cons a l =>
      cases l with
      | nil => simp [h] at hlen
      | cons b l =>
        cases l with
        | nil => simp [h] at hlen
        | cons c l => exact ⟨_,_,_,_,rfl⟩
  rw [he] at hp hs hall
  simp only [List.prod_cons] at hp
  have ap := hall a (by simp)
  have bp := hall b (by simp)
  have cp := hall c (by simp)
  have ab : a ≤ b := (List.pairwise_cons.mp hs).1 b (by simp)
  have hs' := (List.pairwise_cons.mp hs).2
  have bc : b ≤ c := (List.pairwise_cons.mp hs').1 c (by simp)
  have hd (q : ℕ) (hq : q ∈ a::b::c::l) : q ∣ m := by
    rw [← Nat.prod_primeFactorsList hm.ne', he]
    exact List.dvd_prod hq
  have ad := hd a (by simp)
  have bd := hd b (by simp)
  have az : z ≤ a := by by_contra! h; exact hrough a ap h ad
  have posprod (t : List ℕ) (ht : ∀ d ∈ t, d.Prime) : 1 ≤ t.prod := by
    induction t with
    | nil => simp
    | cons d t ih =>
      rw [List.prod_cons]
      exact Nat.mul_pos (ht d (by simp)).pos (ih (fun e he => ht e (by simp [he])))
  have hl := posprod l (fun e he => hall e (by simp [he]))
  have ay : a < y := by
    by_contra! hh
    have hbound : y*y*(y*1) ≤ a*b*(c*l.prod) := by gcongr <;> omega
    nlinarith only [hbound,hp,hy]
  by_cases by' : b < y
  · by_cases eq : a = b
    · left
      refine ⟨a,ap,az,ay,c*l.prod,?_⟩
      rw [← hp, ← eq]; ring
    · exact Or.inr (Or.inl ⟨a,b,ap,bp,az,az.trans ab,ay,by',eq,ad,bd⟩)
  · right; right
    refine ⟨a,b,c,ap,bp,cp,az,ay,by omega,bc,?_⟩
    cases l with
    | nil => simpa [mul_assoc] using hp
    | cons d t =>
      have cd : c ≤ d := (List.pairwise_cons.mp (List.pairwise_cons.mp hs').2).1 d (by simp)
      have ht := posprod t (fun e he => hall e (by simp [he]))
      simp only [List.prod_cons] at hp
      have hbound : 1 * (y * (y * (y*1))) ≤ a*(b*(c*(d*t.prod))) := by
        gcongr <;> first | exact ap.pos | omega
      nlinarith only [hbound,hp,hy]

private theorem chen_swap (P Q : Finset ℕ) (h : ℕ → ℕ → Prop) [DecidableRel h] :
    (∑ q ∈ Q, ((P.filter (h q)).card : ℝ)) =
    ∑ p ∈ P, ((Q.filter (fun q => h q p)).card : ℝ) := by
  simp only [Finset.natCast_card_filter]
  rw [Finset.sum_comm]

private theorem chen_range (n v : ℕ) (hv : 0 < v) (h : v+2 ≤ n) :
    2 ≤ n-v ∧ n-v ≤ n-1 := by omega

private theorem chen_difference (n p b : ℕ) (hn : 2 ≤ n) (hp : 2 ≤ p ∧ p ≤ n-1) (hb : n ≤ b) :
    0 < n-p ∧ n-p < b ∧ n-p+2 ≤ n ∧ n-(n-p) = p := by omega


theorem Conjectures.Goldbach.Chen1973WeightedSieveSwitchingDecomposition : (letI := Classical.propDecidable;
∀ (N z y : ℕ),
  2 ≤ N → 2 ≤ z → z ≤ y → 2 * N ≤ y ^ 3 →
  (let P_primes := (Finset.Icc 2 (2 * N - 1)).filter Nat.Prime;
   let S_P2 := ((P_primes.filter
     (fun p : ℕ => (2 * N - p).primeFactorsList.length ≤ 2)).card : ℝ);
   let S₁ := ((P_primes.filter
     (fun p : ℕ => ∀ q : ℕ, Nat.Prime q → q < z → ¬ (q ∣ (2 * N - p)))).card : ℝ);
   let S₂ := ∑ q ∈ (Finset.Ico z y).filter Nat.Prime,
     ((P_primes.filter (fun p : ℕ =>
       (q ∣ (2 * N - p)) ∧
       (∀ r : ℕ, Nat.Prime r → r < z → ¬ (r ∣ (2 * N - p))))).card : ℝ);
   let S₃ := ((((Finset.Ico z y).filter Nat.Prime) ×ˢ
     (((Finset.Icc y (2 * N)).filter Nat.Prime) ×ˢ
      ((Finset.Icc y (2 * N)).filter Nat.Prime))).filter
     (fun t : ℕ × (ℕ × ℕ) =>
       let q₁ := t.1; let q₂ := t.2.1; let q₃ := t.2.2;
       q₂ ≤ q₃ ∧ q₁ * q₂ * q₃ + 2 ≤ 2 * N ∧
       Nat.Prime (2 * N - q₁ * q₂ * q₃))).card;
   let S_sq := ∑ q ∈ (Finset.Ico z y).filter Nat.Prime,
     ((P_primes.filter (fun p : ℕ => (q ^ 2) ∣ (2 * N - p))).card : ℝ);
   S₁ - ((1 : ℝ) / 2) * S₂ - ((1 : ℝ) / 2) * (S₃ : ℝ) - S_sq ≤ S_P2)) := by
  classical
  intro N z y hN hz hzy hNy
  letI := Classical.propDecidable
  let P := (Finset.Icc 2 (2*N-1)).filter Nat.Prime
  let Q := (Finset.Ico z y).filter Nat.Prime
  let R := (Finset.Icc y (2*N)).filter Nat.Prime
  let good := fun p : ℕ => (2*N-p).primeFactorsList.length ≤ 2
  let rough := fun p : ℕ => ∀ q : ℕ, q.Prime → q < z → ¬q ∣ (2*N-p)
  let small := fun q p : ℕ => q ∣ (2*N-p) ∧ rough p
  let square := fun q p : ℕ => q^2 ∣ (2*N-p)
  let val := fun t : ℕ × (ℕ × ℕ) => t.1*t.2.1*t.2.2
  let T := (Q ×ˢ (R ×ˢ R)).filter (fun t => t.2.1 ≤ t.2.2 ∧ val t + 2 ≤ 2*N ∧ (2*N - val t).Prime)
  let fiber := fun p => T.filter (fun t => 2*N-val t = p)
  change ((P.filter rough).card : ℝ) - 1/2 * (∑ q ∈ Q, ((P.filter (small q)).card : ℝ)) -
    1/2*(T.card : ℝ) - (∑ q ∈ Q, ((P.filter (square q)).card : ℝ)) ≤ (P.filter good).card
  have hT : (T.card : ℝ) = ∑ p ∈ P, ((fiber p).card : ℝ) := by
    norm_cast
    apply Finset.card_eq_sum_card_fiberwise (f := fun t => 2*N-val t)
    intro t ht
    obtain ⟨ht0,_,hp,hpr⟩ := Finset.mem_filter.mp ht
    obtain ⟨ha,hbc⟩ := Finset.mem_product.mp ht0
    obtain ⟨hb,hc⟩ := Finset.mem_product.mp hbc
    have ha' := (Finset.mem_filter.mp ha).2.pos
    have hb' := (Finset.mem_filter.mp hb).2.pos
    have hc' := (Finset.mem_filter.mp hc).2.pos
    have hv : 0 < val t := Nat.mul_pos (Nat.mul_pos ha' hb') hc'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (chen_range (2*N) (val t) hv hp),hpr⟩
  rw [hT, chen_swap P Q small, chen_swap P Q square, Finset.natCast_card_filter, Finset.natCast_card_filter]
  have hpt (p : ℕ) (hp : p ∈ P) :
      (if rough p then (1:ℝ) else 0) - 1/2 * (Q.filter (fun q => small q p)).card -
      1/2*(fiber p).card - (Q.filter (fun q => square q p)).card ≤ (if good p then 1 else 0) := by
    obtain ⟨hp',pp⟩ := Finset.mem_filter.mp hp
    have hpm := Finset.mem_Icc.mp hp'
    obtain ⟨mpos,mlt,mbound,msub⟩ := chen_difference (2*N) p (y^3) (le_trans hN (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1))) hpm hNy
    by_cases hg : good p
    · simp only [if_pos hg]; split <;> linarith [Nat.cast_nonneg ((Q.filter (fun q => small q p)).card : ℕ) (α := ℝ), Nat.cast_nonneg ((fiber p).card : ℕ) (α := ℝ), Nat.cast_nonneg ((Q.filter (fun q => square q p)).card : ℕ) (α := ℝ)]
    simp only [if_neg hg]
    by_cases hr : rough p
    · rw [if_pos hr]
      have len : 2 < (2*N-p).primeFactorsList.length := Nat.lt_of_not_ge hg
      have cases' := chen_cases (2*N-p) z y mpos mlt hr len
      have memQ (a : ℕ) (pa : a.Prime) (za : z ≤ a) (ay : a < y) : a ∈ Q :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨za,ay⟩,pa⟩
      rcases cases' with ⟨a,pa,za,ay,had⟩ | ⟨a,b,pa,pb,za,zb,ay,by',hab,ad,bd⟩ | ⟨a,b,c,pa,pb,pc,za,ay,yb,bc,he⟩
      · have hcard : 1 ≤ (Q.filter (fun q => square q p)).card := Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨memQ a pa za ay,had⟩⟩
        have hreal : (1:ℝ) ≤ (Q.filter (fun q => square q p)).card := by exact_mod_cast hcard
        linarith [Nat.cast_nonneg ((Q.filter (fun q => small q p)).card : ℕ) (α := ℝ), Nat.cast_nonneg ((fiber p).card : ℕ) (α := ℝ)]
      · have hcard : 2 ≤ (Q.filter (fun q => small q p)).card := Finset.one_lt_card.mpr
          ⟨a,Finset.mem_filter.mpr ⟨memQ a pa za ay,ad,hr⟩,b,Finset.mem_filter.mpr ⟨memQ b pb zb by',bd,hr⟩,hab⟩
        have hreal : (2:ℝ) ≤ (Q.filter (fun q => small q p)).card := by exact_mod_cast hcard
        linarith [Nat.cast_nonneg ((fiber p).card : ℕ) (α := ℝ), Nat.cast_nonneg ((Q.filter (fun q => square q p)).card : ℕ) (α := ℝ)]
      · have ad : a ∣ 2*N-p := ⟨b*c,by rw [← he, Nat.mul_assoc]⟩
        have hc : c ≤ 2*N := by
          have hh := Nat.le_of_dvd mpos (show c ∣ 2*N-p from ⟨a*b,by rw [← he,Nat.mul_comm c]⟩)
          exact hh.trans (Nat.sub_le _ _)
        have habc : (a,b,c) ∈ fiber p := by
          have ht : val (a,b,c) = 2*N-p := he
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨memQ a pa za ay, Finset.mem_product.mpr ⟨?_,?_⟩⟩,bc,?_,?_⟩,?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨yb,bc.trans hc⟩,pb⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨yb.trans bc,hc⟩,pc⟩
          · simpa only [ht] using mbound
          · simpa only [ht,msub] using pp
          · simpa only [ht] using msub
        have ha : 0 < (Q.filter (fun q => small q p)).card := Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨memQ a pa za ay,ad,hr⟩⟩
        have ht : 0 < (fiber p).card := Finset.card_pos.mpr ⟨_,habc⟩
        have ha' : (1:ℝ) ≤ (Q.filter (fun q => small q p)).card := by exact_mod_cast ha
        have ht' : (1:ℝ) ≤ (fiber p).card := by exact_mod_cast ht
        linarith [Nat.cast_nonneg ((Q.filter (fun q => square q p)).card : ℕ) (α := ℝ)]
    · rw [if_neg hr]
      linarith [Nat.cast_nonneg ((Q.filter (fun q => small q p)).card : ℕ) (α := ℝ), Nat.cast_nonneg ((fiber p).card : ℕ) (α := ℝ), Nat.cast_nonneg ((Q.filter (fun q => square q p)).card : ℕ) (α := ℝ)]
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using Finset.sum_le_sum hpt
