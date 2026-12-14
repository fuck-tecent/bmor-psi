import Mathlib

private lemma transferFibers : (by
  classical
  exact ∀ (N c : ℝ) (y : ℕ) (P : Finset (ℕ × ℕ)) (F G : Finset ℕ),
    0 < N → 0 < c → Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) →
    Set.InjOn Prod.snd (P : Set (ℕ × ℕ)) →
    (∀ z ∈ P, z.1 ∈ Nat.smoothNumbers y ∧ z.2 ∈ Nat.smoothNumbers y ∧
      N ^ 2 < (z.1 : ℝ) * z.2 ∧ (z.1 : ℝ) * z.2 ≤ N ^ 2 + c * N) →
    let R := P.filter (fun z => z.1 ∉ F ∧ z.2 ∉ G)
    let U := (Finset.Icc (⌊N ^ 2⌋₊ + 1) ⌊N ^ 2 + c * N⌋₊).filter
      (fun n : ℕ => n ∈ Nat.smoothNumbers y)
    P.card ≤ F.card + G.card + R.card ∧
    (∀ K : ℝ, 0 < K →
      (∀ r ∈ R.image (fun z => z.1 * z.2),
        (((R.filter (fun z => z.1 * z.2 = r)).card : ℝ)) ≤ K) →
      (P.card : ℝ) ≤ (F.card : ℝ) + (G.card : ℝ) + K * (U.card : ℝ))) := by
  classical
  intro N c y P F G _ _ h1 h2 hp R U
  let A := P.filter fun z => z.1 ∈ F
  let B := P.filter fun z => z.2 ∈ G
  have a : A.card ≤ F.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · exact fun _ hz => (Finset.mem_filter.mp hz).2
    exact h1.mono (show (A : Set (ℕ × ℕ)) ⊆ P from fun _ h => (Finset.mem_filter.mp h).1)
  have b : B.card ≤ G.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · exact fun _ hz => (Finset.mem_filter.mp hz).2
    exact h2.mono (show (B : Set (ℕ × ℕ)) ⊆ P from fun _ h => (Finset.mem_filter.mp h).1)
  have sub : P ⊆ A ∪ B ∪ R := by
    intro z hz
    simp only [A,B,R,Finset.mem_union,Finset.mem_filter,hz,true_and]
    tauto
  have m : P.card ≤ F.card + G.card + R.card := by
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add a b)) _))
  refine ⟨m,?_⟩
  intro K hK h
  let I := R.image fun z => z.1*z.2
  have inc : I ⊆ U := by
    intro r hr
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨s,t,l,u⟩ := hp z (Finset.mem_filter.mp hz).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,Nat.mul_mem_smoothNumbers s t⟩
    · apply Nat.succ_le_of_lt
      apply (Nat.floor_lt (sq_nonneg N)).mpr
      simpa only [Nat.cast_mul] using l
    apply Nat.le_floor
    simpa only [Nat.cast_mul] using u
  have q : (R.card : ℝ) ≤ K * U.card := by
    rw [Finset.card_eq_sum_card_image (fun z : ℕ × ℕ => z.1*z.2) R,Nat.cast_sum]
    apply (Finset.sum_le_sum h).trans
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card inc)) hK.le
  exact le_trans (by exact_mod_cast m : (P.card:ℝ) ≤ F.card + (G.card:ℝ) + R.card)
    (add_le_add_right q _)

open Filter

lemma transferCore : (by
  classical
  exact ∀ (α c E : ℝ), 0 < α → 0 < c →
    let c₀ := min c 1
    (
      ∃ (H : ℕ) (B κ : ℝ), 5 ≤ H ∧ 0 < B ∧ 0 < κ ∧
        ∀ᶠ N : ℝ in Filter.atTop,
          ∃ P : Finset (ℕ × ℕ),
            κ * N ≤ (P.card : ℝ) ∧
            Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (P : Set (ℕ × ℕ)) ∧
            ∀ z ∈ P,
              1 ≤ z.1 ∧ 1 ≤ z.2 ∧ (z.1 : ℝ) ≤ B * N ∧ (z.2 : ℝ) ≤ B * N ∧
              c₀ * N / (3 * H) ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ c₀ * N / (2 * H) ∧
              z.1 ∈ Nat.smoothNumbers (⌊N ^ (2 * α)⌋₊ + 1) ∧
              z.2 ∈ Nat.smoothNumbers (⌊N ^ (2 * α)⌋₊ + 1) ∧
              N ^ 2 < (z.1 : ℝ) * z.2 ∧ (z.1 : ℝ) * z.2 ≤ N ^ 2 + c₀ * N
    ) →
    (∀ H : ℕ, 5 ≤ H → ∀ B : ℝ, 0 < B → ∃ F : ℝ → Finset ℕ,
      Filter.Tendsto (fun N => ((F N).card:ℝ)/N) Filter.atTop (nhds 0) ∧
      ∀ᶠ N : ℝ in Filter.atTop, ∀ R : Finset (ℕ × ℕ),
        Set.InjOn Prod.fst (R : Set (ℕ × ℕ)) →
        (∀ z ∈ R, 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ (z.1 : ℝ) ≤ B * N ∧ (z.2 : ℝ) ≤ B * N ∧
          c₀ * N / (3 * H) ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ c₀ * N / (2 * H) ∧
          z.1 ∉ F N ∧ z.2 ∉ F N) →
        ∀ r ∈ R.image (fun z => z.1*z.2),
          ((R.filter (fun z => z.1*z.2=r)).card : ℝ) ≤ (Real.log (N^2))^E) →
    ∃ A X : ℝ, 0 < A ∧ 1 < X ∧ ∀ x : ℝ, X ≤ x →
      let targets := (Finset.Icc (⌊x⌋₊ + 1) ⌊x + c * Real.sqrt x⌋₊).filter
        (fun n : ℕ => n ∈ Nat.smoothNumbers (⌊x ^ α⌋₊ + 1))
      A * Real.sqrt x / (Real.log x) ^ (E) ≤ (targets.card : ℝ)) := by
  classical
  intro α c E _ hc c₀ p cost
  obtain ⟨H,B,κ,hh,hb,hk,hp⟩ := p
  obtain ⟨F,zero,est⟩ := cost H hh B hb
  obtain ⟨q,hq⟩ := eventually_atTop.1
    (hp.and (est.and (zero.eventually (gt_mem_nhds (by positivity : (0:ℝ) < κ/4)))))
  refine ⟨κ/2,max 2 (q^2),by positivity,by linarith [le_max_left (2:ℝ) (q^2)],?_⟩
  intro x hx targets
  have x2 := (le_max_left (2:ℝ) (q^2)).trans hx
  have xq := (le_max_right (2:ℝ) (q^2)).trans hx
  let N := Real.sqrt x
  have eq : N^2 = x := Real.sq_sqrt (by linarith)
  have hn : 0 < N := Real.sqrt_pos.mpr (by linarith)
  have lt : q ≤ N := by nlinarith
  obtain ⟨⟨P,lower,h1,h2,hz⟩,upper,tail⟩ := hq N lt
  have small : ((F N).card:ℝ) < κ/4*N := (div_lt_iff₀ hn).mp tail
  let R := P.filter fun z => z.1 ∉ F N ∧ z.2 ∉ F N
  have sub : (R : Set (ℕ × ℕ)) ⊆ P := fun _ h => (Finset.mem_filter.mp h).1
  have cap := upper R (h1.mono sub) (by
    intro z h
    obtain ⟨a,b,d,e,f,g,_⟩ := hz z (sub h)
    exact ⟨a,b,d,e,f,g,(Finset.mem_filter.mp h).2⟩)
  have pos : 0 < (Real.log x)^E := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hit := transferFibers N c (⌊N^(2*α)⌋₊+1) P (F N) (F N) hn hc h1 h2 (by
    intro z h
    obtain ⟨_,_,_,_,_,_,a,b,d,e⟩ := hz z h
    exact ⟨a,b,d,e.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (min_le_left c 1) hn.le) _)⟩)
  rw [eq] at cap
  have final := hit.2 _ pos cap
  have ex : N^(2*α) = x^α := by
    rw [Real.rpow_mul hn.le,Real.rpow_two,eq]
  rw [eq,ex] at final
  change (P.card : ℝ) ≤ (F N).card + ((F N).card:ℝ) + (Real.log x)^E * targets.card at final
  apply (div_le_iff₀ pos).mpr
  change κ/2*N ≤ (targets.card:ℝ)*(Real.log x)^E
  linarith only [small,lower,final]

lemma elemGrowth (ε : ℝ) (he : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ N : ℝ in Filter.atTop, ∀ m : ℕ, (m:ℝ) ≤ 2*((1+δ)*Real.log (Real.log N)) →
      (2:ℝ)^m ≤ (Real.log (N^2))^(2*Real.log 2+ε) := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ := ε / (2 * Real.log 2)
  have hd : 2*Real.log 2*δ = ε := by unfold δ; field_simp
  refine ⟨δ,by unfold δ; positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with N hN
  intro m hm
  have hp := Real.log_pos hN
  apply le_trans _ (Real.rpow_le_rpow hp.le (show Real.log N ≤ Real.log (N^2) by
    rw [Real.log_pow]; norm_num;linarith) (by positivity : 0 ≤ 2*Real.log 2+ε))
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    Real.rpow_def_of_pos hp,Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left hm ht.le,congrArg (fun x => x*Real.log (Real.log N)) hd]

private lemma divisorMultiplicity : (by
  classical
  exact ∀ u : ℕ, 0 < u → u.divisors.card ≤ 2 ^ ArithmeticFunction.cardFactors u) := by
  intro u hu
  rw [Nat.card_divisors hu.ne', ArithmeticFunction.cardFactors_eq_sum_factorization,
    Finsupp.sum, Nat.support_factorization, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  intro p _
  exact (Nat.lt_two_pow_self : u.factorization p < 2 ^ u.factorization p)
theorem Conjectures.Goldbach.GranvilleElementarySmoothIntervalCountTransfer : (by
  classical
  exact ∀ (α c ε : ℝ), 0 < α → 0 < c → 0 < ε →
    let c₀ := min c 1
    (
      ∃ (H : ℕ) (B κ : ℝ), 5 ≤ H ∧ 0 < B ∧ 0 < κ ∧
        ∀ᶠ N : ℝ in Filter.atTop,
          ∃ P : Finset (ℕ × ℕ),
            κ * N ≤ (P.card : ℝ) ∧
            Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (P : Set (ℕ × ℕ)) ∧
            ∀ z ∈ P,
              1 ≤ z.1 ∧ 1 ≤ z.2 ∧ (z.1 : ℝ) ≤ B * N ∧ (z.2 : ℝ) ≤ B * N ∧
              c₀ * N / (3 * H) ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ c₀ * N / (2 * H) ∧
              z.1 ∈ Nat.smoothNumbers (⌊N ^ (2 * α)⌋₊ + 1) ∧
              z.2 ∈ Nat.smoothNumbers (⌊N ^ (2 * α)⌋₊ + 1) ∧
              N ^ 2 < (z.1 : ℝ) * z.2 ∧ (z.1 : ℝ) * z.2 ≤ N ^ 2 + c₀ * N
    ) →
    (
      ∀ (B δ : ℝ), 0 < B → 0 < δ →
        Filter.Tendsto (fun N : ℝ =>
          ((((Finset.Icc 1 ⌊B * N⌋₊).filter (fun u : ℕ =>
            (1 + δ) * Real.log (Real.log N) < (ArithmeticFunction.cardFactors u : ℝ))).card : ℝ) / N))
          Filter.atTop (nhds 0)
    ) →
    ∃ A X : ℝ, 0 < A ∧ 1 < X ∧ ∀ x : ℝ, X ≤ x →
      let targets := (Finset.Icc (⌊x⌋₊ + 1) ⌊x + c * Real.sqrt x⌋₊).filter
        (fun n : ℕ => n ∈ Nat.smoothNumbers (⌊x ^ α⌋₊ + 1))
      A * Real.sqrt x / (Real.log x) ^ (2 * Real.log 2 + ε) ≤ (targets.card : ℝ)) := by
  classical
  intro α c ε ha hc he c₀ p tail
  refine transferCore α c (2*Real.log 2+ε) ha hc p ?_
  intro H _ B hb
  obtain ⟨δ,hd,growth⟩ := elemGrowth ε he
  let F := fun N : ℝ => (Finset.Icc 1 ⌊B*N⌋₊).filter fun u : ℕ =>
    (1+δ)*Real.log (Real.log N) < (ArithmeticFunction.cardFactors u : ℝ)
  refine ⟨F,tail B δ hb hd,?_⟩
  filter_upwards [growth] with N grow
  intro R inj hz r hr
  obtain ⟨z,hz₀,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨a,b,d,e,_,_,u,v⟩ := hz z hz₀
  have bound (j : ℕ) (lo : 1 ≤ j) (hi : (j:ℝ) ≤ B*N) (ok : j ∉ F N) :
      (ArithmeticFunction.cardFactors j : ℝ) ≤ (1+δ)*Real.log (Real.log N) :=
    le_of_not_gt fun h => ok (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,Nat.le_floor hi⟩,h⟩)
  have pos : 0 < z.1*z.2 := Nat.mul_pos a b
  have card : (R.filter (fun w => w.1*w.2=z.1*z.2)).card ≤ (z.1*z.2).divisors.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro w hw
      refine Nat.mem_divisors.mpr ⟨?_,pos.ne'⟩
      exact ⟨w.2,(Finset.mem_filter.mp hw).2.symm⟩
    exact inj.mono fun _ h => (Finset.mem_filter.mp h).1
  refine le_trans (Nat.cast_le.mpr (card.trans (divisorMultiplicity _ pos))) ?_
  rw [Nat.cast_pow,Nat.cast_ofNat]
  apply grow
  rw [ArithmeticFunction.cardFactors_mul (by omega : z.1 ≠ 0) (by omega : z.2 ≠ 0),Nat.cast_add]
  linarith only [bound _ a d u,bound _ b e v]
