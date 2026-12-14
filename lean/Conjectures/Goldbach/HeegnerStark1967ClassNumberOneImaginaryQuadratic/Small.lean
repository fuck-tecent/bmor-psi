import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic.Finite

namespace HeegnerForm

private def smallPairs : List (ℕ × ℕ) :=
  [(3,1),(3,3),(5,3),(5,1),(5,5),(7,3),(7,5),(7,1),(7,7),(9,3),(9,9),
   (11,5),(11,7),(11,9),(11,3),(11,1),(11,11),(13,7),(13,9),(13,11),(13,1),
   (13,5),(13,3),(13,13),(17,13),(17,15),(17,3),(17,5),(17,7),(19,17),
   (23,3),(19,15),(19,9),(17,11),(23,7),(17,1),(19,13),(25,5),(41,7),(23,11),
   (23,15),(19,5),(29,27),(25,15),(19,7),(23,21),(29,25),(17,17),(29,15),
   (17,9),(41,11),(23,13),(41,13),(19,3),(29,21),(31,17)]

private def pairWorks (d : ℕ) (ab : ℕ × ℕ) : Prop :=
  let a := ab.1
  let b := ab.2
  let c := (d+b*b)/(4*a)
  4*a*c = d+b*b ∧ 1 < a ∧ b ≤ a ∧ a ≤ c ∧ Nat.gcd (Nat.gcd a b) c = 1

private instance (d : ℕ) (ab : ℕ × ℕ) : Decidable (pairWorks d ab) := by
  unfold pairWorks
  infer_instance

private def smallTest (d : ℕ) : Bool :=
  smallPairs.any (fun ab => decide (pairWorks d ab)) ||
    [3,11,19,27,43,67,163].contains d

set_option maxHeartbeats 1400000 in
private theorem small_run_0 : ∀ i : Fin 64, smallTest (8*(0+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_1 : ∀ i : Fin 64, smallTest (8*(64+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_2 : ∀ i : Fin 64, smallTest (8*(128+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_3 : ∀ i : Fin 64, smallTest (8*(192+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_4 : ∀ i : Fin 64, smallTest (8*(256+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_5 : ∀ i : Fin 64, smallTest (8*(320+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_6 : ∀ i : Fin 64, smallTest (8*(384+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_7 : ∀ i : Fin 64, smallTest (8*(448+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_8 : ∀ i : Fin 64, smallTest (8*(512+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_9 : ∀ i : Fin 64, smallTest (8*(576+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_10 : ∀ i : Fin 64, smallTest (8*(640+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_11 : ∀ i : Fin 64, smallTest (8*(704+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_12 : ∀ i : Fin 64, smallTest (8*(768+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_13 : ∀ i : Fin 64, smallTest (8*(832+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_14 : ∀ i : Fin 64, smallTest (8*(896+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_15 : ∀ i : Fin 64, smallTest (8*(960+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_16 : ∀ i : Fin 64, smallTest (8*(1024+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_17 : ∀ i : Fin 64, smallTest (8*(1088+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_18 : ∀ i : Fin 64, smallTest (8*(1152+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_19 : ∀ i : Fin 64, smallTest (8*(1216+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_20 : ∀ i : Fin 64, smallTest (8*(1280+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_21 : ∀ i : Fin 64, smallTest (8*(1344+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_22 : ∀ i : Fin 64, smallTest (8*(1408+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_23 : ∀ i : Fin 64, smallTest (8*(1472+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_24 : ∀ i : Fin 64, smallTest (8*(1536+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_25 : ∀ i : Fin 64, smallTest (8*(1600+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_26 : ∀ i : Fin 64, smallTest (8*(1664+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_27 : ∀ i : Fin 64, smallTest (8*(1728+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_28 : ∀ i : Fin 64, smallTest (8*(1792+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_29 : ∀ i : Fin 64, smallTest (8*(1856+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_30 : ∀ i : Fin 64, smallTest (8*(1920+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_31 : ∀ i : Fin 64, smallTest (8*(1984+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_32 : ∀ i : Fin 64, smallTest (8*(2048+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_33 : ∀ i : Fin 64, smallTest (8*(2112+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_34 : ∀ i : Fin 64, smallTest (8*(2176+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_35 : ∀ i : Fin 64, smallTest (8*(2240+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_36 : ∀ i : Fin 64, smallTest (8*(2304+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_37 : ∀ i : Fin 64, smallTest (8*(2368+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_38 : ∀ i : Fin 64, smallTest (8*(2432+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_39 : ∀ i : Fin 64, smallTest (8*(2496+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_40 : ∀ i : Fin 64, smallTest (8*(2560+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_41 : ∀ i : Fin 64, smallTest (8*(2624+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_42 : ∀ i : Fin 64, smallTest (8*(2688+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_43 : ∀ i : Fin 64, smallTest (8*(2752+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_44 : ∀ i : Fin 64, smallTest (8*(2816+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_45 : ∀ i : Fin 64, smallTest (8*(2880+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_46 : ∀ i : Fin 64, smallTest (8*(2944+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_47 : ∀ i : Fin 64, smallTest (8*(3008+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_48 : ∀ i : Fin 64, smallTest (8*(3072+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_49 : ∀ i : Fin 64, smallTest (8*(3136+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_50 : ∀ i : Fin 64, smallTest (8*(3200+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_51 : ∀ i : Fin 64, smallTest (8*(3264+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_52 : ∀ i : Fin 64, smallTest (8*(3328+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_53 : ∀ i : Fin 64, smallTest (8*(3392+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_54 : ∀ i : Fin 64, smallTest (8*(3456+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_55 : ∀ i : Fin 64, smallTest (8*(3520+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_56 : ∀ i : Fin 64, smallTest (8*(3584+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_57 : ∀ i : Fin 64, smallTest (8*(3648+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_58 : ∀ i : Fin 64, smallTest (8*(3712+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_59 : ∀ i : Fin 64, smallTest (8*(3776+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_60 : ∀ i : Fin 64, smallTest (8*(3840+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_61 : ∀ i : Fin 64, smallTest (8*(3904+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_62 : ∀ i : Fin 64, smallTest (8*(3968+i.val)+3) = true := by decide

set_option maxHeartbeats 1400000 in
private theorem small_run_63 : ∀ i : Fin 64, smallTest (8*(4032+i.val)+3) = true := by decide

private theorem all_small (b : Fin 64) : ∀ i : Fin 64, smallTest (8*(64*b.val+i.val)+3) = true := by
  obtain ⟨v,hv⟩ := b
  change ∀ i : Fin 64, smallTest (8*(64*v+i.val)+3) = true
  interval_cases v
  · exact small_run_0
  · exact small_run_1
  · exact small_run_2
  · exact small_run_3
  · exact small_run_4
  · exact small_run_5
  · exact small_run_6
  · exact small_run_7
  · exact small_run_8
  · exact small_run_9
  · exact small_run_10
  · exact small_run_11
  · exact small_run_12
  · exact small_run_13
  · exact small_run_14
  · exact small_run_15
  · exact small_run_16
  · exact small_run_17
  · exact small_run_18
  · exact small_run_19
  · exact small_run_20
  · exact small_run_21
  · exact small_run_22
  · exact small_run_23
  · exact small_run_24
  · exact small_run_25
  · exact small_run_26
  · exact small_run_27
  · exact small_run_28
  · exact small_run_29
  · exact small_run_30
  · exact small_run_31
  · exact small_run_32
  · exact small_run_33
  · exact small_run_34
  · exact small_run_35
  · exact small_run_36
  · exact small_run_37
  · exact small_run_38
  · exact small_run_39
  · exact small_run_40
  · exact small_run_41
  · exact small_run_42
  · exact small_run_43
  · exact small_run_44
  · exact small_run_45
  · exact small_run_46
  · exact small_run_47
  · exact small_run_48
  · exact small_run_49
  · exact small_run_50
  · exact small_run_51
  · exact small_run_52
  · exact small_run_53
  · exact small_run_54
  · exact small_run_55
  · exact small_run_56
  · exact small_run_57
  · exact small_run_58
  · exact small_run_59
  · exact small_run_60
  · exact small_run_61
  · exact small_run_62
  · exact small_run_63

private theorem not_unique_of_pairWorks {d : ℕ} (hmod : d % 8 = 3) {ab : ℕ × ℕ}
    (h : pairWorks d ab) : ¬∃! t, Reduced d t := by
  rcases ab with ⟨a,b⟩
  let c := (d+b*b)/(4*a)
  change 4*a*c = d+b*b ∧ 1 < a ∧ b ≤ a ∧ a ≤ c ∧ Nat.gcd (Nat.gcd a b) c = 1 at h
  obtain ⟨hm, ha, hb, hac, hg⟩ := h
  have hw : Reduced d ((a:ℤ),(b:ℤ),(c:ℤ)) := by
    unfold Reduced
    dsimp only
    refine ⟨by omega,by omega,?_,?_,by omega,by omega,by omega,by intros;omega⟩
    · exact hg
    · have he : (4:ℤ)*(a:ℤ)*c = (d:ℤ)+(b:ℤ)*b := by exact_mod_cast hm
      nlinarith only [he]
  let u := (d+1)/4
  have hu : 4*u=d+1 := by dsimp [u]; omega
  have hp : Reduced d (1,1,(u:ℤ)) := by norm_num [Reduced];omega
  rintro ⟨t,_,ht⟩
  have he := congrArg Prod.fst ((ht _ hw).trans (ht _ hp).symm)
  change (a:ℤ) = 1 at he
  omega

theorem small_eq_of_unique {d : ℕ} (hsmall : d < 32768) (hmod : d % 8 = 3)
    (h27 : d ≠ 27) (hu : ∃! t, Reduced d t) :
    d ∈ ({3,4,7,8,11,19,43,67,163} : Finset ℕ) := by
  let b : Fin 64 := ⟨d/512,by omega⟩
  let i : Fin 64 := ⟨(d/8) % 64,Nat.mod_lt _ (by decide)⟩
  have he : 8*(64*b.val+i.val)+3 = d := by dsimp [b,i];omega
  have ht := all_small b i
  rw [he] at ht
  simp only [smallTest, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at ht
  rcases ht with ⟨ab,_,hab⟩|hs
  · exact (not_unique_of_pairWorks hmod hab hu).elim
  · simp at hs
    simp
    omega

end HeegnerForm
