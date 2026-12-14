import Conjectures.Oeis.A179967.H0CertTrees

noncomputable section

namespace A179967H0Cert

open List


theorem step_uc_0_sorted_mass :
    checkSortedMass safeV T1 (sumOutUC 8 T0) = true := by decide +kernel

theorem step_uc_0_pred_T1 : checkPredUC T0 8 T1 = true := by decide +kernel
theorem step_uc_0_pred : checkPredUC T0 8 T1 = true := step_uc_0_pred_T1

theorem step_v_0_sorted_mass :
    checkSortedMass safeUC T2 (sumOutV false 7 T1) = true := by decide +kernel

theorem step_v_0_pred_T2 : checkPredV T1 false 7 T2 = true := by decide +kernel
theorem step_v_0_pred : checkPredV T1 false 7 T2 = true := step_v_0_pred_T2

theorem step_uc_1_sorted_mass :
    checkSortedMass safeV T3 (sumOutUC 7 T2) = true := by decide +kernel

theorem step_uc_1_pred_T3 : checkPredUC T2 7 T3 = true := by decide +kernel
theorem step_uc_1_pred : checkPredUC T2 7 T3 = true := step_uc_1_pred_T3

theorem step_v_1_sorted_mass :
    checkSortedMass safeUC T4 (sumOutV false 6 T3) = true := by decide +kernel

theorem step_v_1_pred_T4 : checkPredV T3 false 6 T4 = true := by decide +kernel
theorem step_v_1_pred : checkPredV T3 false 6 T4 = true := step_v_1_pred_T4

theorem step_uc_2_sorted_mass :
    checkSortedMass safeV T5 (sumOutUC 6 T4) = true := by decide +kernel

theorem step_uc_2_pred_T5 : checkPredUC T4 6 T5 = true := by decide +kernel
theorem step_uc_2_pred : checkPredUC T4 6 T5 = true := step_uc_2_pred_T5

theorem step_v_2_sorted_mass :
    checkSortedMass safeUC T6 (sumOutV false 5 T5) = true := by decide +kernel

theorem step_v_2_pred_T6 : checkPredV T5 false 5 T6 = true := by decide +kernel
theorem step_v_2_pred : checkPredV T5 false 5 T6 = true := step_v_2_pred_T6

theorem step_uc_3_sorted_mass :
    checkSortedMass safeV T7 (sumOutUC 5 T6) = true := by decide +kernel

theorem step_uc_3_pred_T7L : checkPredUC T6 5 T7L = true := by decide +kernel
theorem step_uc_3_pred_T7R : checkPredUC T6 5 T7R = true := by decide +kernel
theorem step_uc_3_pred_T7 : checkPredUC T6 5 T7 = true :=
  checkPredUC_node (by decide +kernel) step_uc_3_pred_T7L step_uc_3_pred_T7R
theorem step_uc_3_pred : checkPredUC T6 5 T7 = true := step_uc_3_pred_T7

theorem step_v_3_sorted_mass :
    checkSortedMass safeUC T8 (sumOutV false 4 T7) = true := by decide +kernel

theorem step_v_3_pred_T8L : checkPredV T7 false 4 T8L = true := by decide +kernel
theorem step_v_3_pred_T8R : checkPredV T7 false 4 T8R = true := by decide +kernel
theorem step_v_3_pred_T8 : checkPredV T7 false 4 T8 = true :=
  checkPredV_node (by decide +kernel) step_v_3_pred_T8L step_v_3_pred_T8R
theorem step_v_3_pred : checkPredV T7 false 4 T8 = true := step_v_3_pred_T8

theorem step_uc_4_sorted_mass :
    checkSortedMass safeV T9 (sumOutUC 4 T8) = true := by decide +kernel

theorem step_uc_4_pred_T9LL : checkPredUC T8 4 T9LL = true := by decide +kernel
theorem step_uc_4_pred_T9LR : checkPredUC T8 4 T9LR = true := by decide +kernel
theorem step_uc_4_pred_T9L : checkPredUC T8 4 T9L = true :=
  checkPredUC_node (by decide +kernel) step_uc_4_pred_T9LL step_uc_4_pred_T9LR
theorem step_uc_4_pred_T9RL : checkPredUC T8 4 T9RL = true := by decide +kernel
theorem step_uc_4_pred_T9RR : checkPredUC T8 4 T9RR = true := by decide +kernel
theorem step_uc_4_pred_T9R : checkPredUC T8 4 T9R = true :=
  checkPredUC_node (by decide +kernel) step_uc_4_pred_T9RL step_uc_4_pred_T9RR
theorem step_uc_4_pred_T9 : checkPredUC T8 4 T9 = true :=
  checkPredUC_node (by decide +kernel) step_uc_4_pred_T9L step_uc_4_pred_T9R
theorem step_uc_4_pred : checkPredUC T8 4 T9 = true := step_uc_4_pred_T9

theorem step_v_4_sorted_mass :
    checkSortedMass safeUC T10 (sumOutV false 3 T9) = true := by decide +kernel

theorem step_v_4_pred_T10LL : checkPredV T9 false 3 T10LL = true := by decide +kernel
theorem step_v_4_pred_T10LR : checkPredV T9 false 3 T10LR = true := by decide +kernel
theorem step_v_4_pred_T10L : checkPredV T9 false 3 T10L = true :=
  checkPredV_node (by decide +kernel) step_v_4_pred_T10LL step_v_4_pred_T10LR
theorem step_v_4_pred_T10RL : checkPredV T9 false 3 T10RL = true := by decide +kernel
theorem step_v_4_pred_T10RR : checkPredV T9 false 3 T10RR = true := by decide +kernel
theorem step_v_4_pred_T10R : checkPredV T9 false 3 T10R = true :=
  checkPredV_node (by decide +kernel) step_v_4_pred_T10RL step_v_4_pred_T10RR
theorem step_v_4_pred_T10 : checkPredV T9 false 3 T10 = true :=
  checkPredV_node (by decide +kernel) step_v_4_pred_T10L step_v_4_pred_T10R
theorem step_v_4_pred : checkPredV T9 false 3 T10 = true := step_v_4_pred_T10

theorem step_uc_5_sorted_mass :
    checkSortedMass safeV T11 (sumOutUC 3 T10) = true := by decide +kernel

theorem step_uc_5_pred_T11LLL : checkPredUC T10 3 T11LLL = true := by decide +kernel
theorem step_uc_5_pred_T11LLR : checkPredUC T10 3 T11LLR = true := by decide +kernel
theorem step_uc_5_pred_T11LL : checkPredUC T10 3 T11LL = true :=
  checkPredUC_node (by decide +kernel) step_uc_5_pred_T11LLL step_uc_5_pred_T11LLR
theorem step_uc_5_pred_T11LRL : checkPredUC T10 3 T11LRL = true := by decide +kernel
theorem step_uc_5_pred_T11LRR : checkPredUC T10 3 T11LRR = true := by decide +kernel
theorem step_uc_5_pred_T11LR : checkPredUC T10 3 T11LR = true :=
  checkPredUC_node (by decide +kernel) step_uc_5_pred_T11LRL step_uc_5_pred_T11LRR
theorem step_uc_5_pred_T11L : checkPredUC T10 3 T11L = true :=
  checkPredUC_node (by decide +kernel) step_uc_5_pred_T11LL step_uc_5_pred_T11LR
theorem step_uc_5_pred_T11RLL : checkPredUC T10 3 T11RLL = true := by decide +kernel
theorem step_uc_5_pred_T11RLR : checkPredUC T10 3 T11RLR = true := by decide +kernel
theorem step_uc_5_pred_T11RL : checkPredUC T10 3 T11RL = true :=
  checkPredUC_node (by decide +kernel) step_uc_5_pred_T11RLL step_uc_5_pred_T11RLR
theorem step_uc_5_pred_T11RRL : checkPredUC T10 3 T11RRL = true := by decide +kernel
theorem step_uc_5_pred_T11RRR : checkPredUC T10 3 T11RRR = true := by decide +kernel
theorem step_uc_5_pred_T11RR : checkPredUC T10 3 T11RR = true :=
  checkPredUC_node (by decide +kernel) step_uc_5_pred_T11RRL step_uc_5_pred_T11RRR
theorem step_uc_5_pred_T11R : checkPredUC T10 3 T11R = true :=
  checkPredUC_node (by decide +kernel) step_uc_5_pred_T11RL step_uc_5_pred_T11RR
theorem step_uc_5_pred_T11 : checkPredUC T10 3 T11 = true :=
  checkPredUC_node (by decide +kernel) step_uc_5_pred_T11L step_uc_5_pred_T11R
theorem step_uc_5_pred : checkPredUC T10 3 T11 = true := step_uc_5_pred_T11

theorem step_v_5_sorted_mass :
    checkSortedMass safeUC T12 (sumOutV false 2 T11) = true := by decide +kernel

theorem step_v_5_pred_T12LLL : checkPredV T11 false 2 T12LLL = true := by decide +kernel
theorem step_v_5_pred_T12LLR : checkPredV T11 false 2 T12LLR = true := by decide +kernel
theorem step_v_5_pred_T12LL : checkPredV T11 false 2 T12LL = true :=
  checkPredV_node (by decide +kernel) step_v_5_pred_T12LLL step_v_5_pred_T12LLR
theorem step_v_5_pred_T12LRL : checkPredV T11 false 2 T12LRL = true := by decide +kernel
theorem step_v_5_pred_T12LRR : checkPredV T11 false 2 T12LRR = true := by decide +kernel
theorem step_v_5_pred_T12LR : checkPredV T11 false 2 T12LR = true :=
  checkPredV_node (by decide +kernel) step_v_5_pred_T12LRL step_v_5_pred_T12LRR
theorem step_v_5_pred_T12L : checkPredV T11 false 2 T12L = true :=
  checkPredV_node (by decide +kernel) step_v_5_pred_T12LL step_v_5_pred_T12LR
theorem step_v_5_pred_T12RLL : checkPredV T11 false 2 T12RLL = true := by decide +kernel
theorem step_v_5_pred_T12RLR : checkPredV T11 false 2 T12RLR = true := by decide +kernel
theorem step_v_5_pred_T12RL : checkPredV T11 false 2 T12RL = true :=
  checkPredV_node (by decide +kernel) step_v_5_pred_T12RLL step_v_5_pred_T12RLR
theorem step_v_5_pred_T12RRL : checkPredV T11 false 2 T12RRL = true := by decide +kernel
theorem step_v_5_pred_T12RRR : checkPredV T11 false 2 T12RRR = true := by decide +kernel
theorem step_v_5_pred_T12RR : checkPredV T11 false 2 T12RR = true :=
  checkPredV_node (by decide +kernel) step_v_5_pred_T12RRL step_v_5_pred_T12RRR
theorem step_v_5_pred_T12R : checkPredV T11 false 2 T12R = true :=
  checkPredV_node (by decide +kernel) step_v_5_pred_T12RL step_v_5_pred_T12RR
theorem step_v_5_pred_T12 : checkPredV T11 false 2 T12 = true :=
  checkPredV_node (by decide +kernel) step_v_5_pred_T12L step_v_5_pred_T12R
theorem step_v_5_pred : checkPredV T11 false 2 T12 = true := step_v_5_pred_T12

theorem step_uc_6_sorted_mass :
    checkSortedMass safeV T13 (sumOutUC 2 T12) = true := by decide +kernel

theorem step_uc_6_pred_T13LLL : checkPredUC T12 2 T13LLL = true := by decide +kernel
theorem step_uc_6_pred_T13LLR : checkPredUC T12 2 T13LLR = true := by decide +kernel
theorem step_uc_6_pred_T13LL : checkPredUC T12 2 T13LL = true :=
  checkPredUC_node (by decide +kernel) step_uc_6_pred_T13LLL step_uc_6_pred_T13LLR
theorem step_uc_6_pred_T13LRL : checkPredUC T12 2 T13LRL = true := by decide +kernel
theorem step_uc_6_pred_T13LRR : checkPredUC T12 2 T13LRR = true := by decide +kernel
theorem step_uc_6_pred_T13LR : checkPredUC T12 2 T13LR = true :=
  checkPredUC_node (by decide +kernel) step_uc_6_pred_T13LRL step_uc_6_pred_T13LRR
theorem step_uc_6_pred_T13L : checkPredUC T12 2 T13L = true :=
  checkPredUC_node (by decide +kernel) step_uc_6_pred_T13LL step_uc_6_pred_T13LR
theorem step_uc_6_pred_T13RLL : checkPredUC T12 2 T13RLL = true := by decide +kernel
theorem step_uc_6_pred_T13RLR : checkPredUC T12 2 T13RLR = true := by decide +kernel
theorem step_uc_6_pred_T13RL : checkPredUC T12 2 T13RL = true :=
  checkPredUC_node (by decide +kernel) step_uc_6_pred_T13RLL step_uc_6_pred_T13RLR
theorem step_uc_6_pred_T13RRL : checkPredUC T12 2 T13RRL = true := by decide +kernel
theorem step_uc_6_pred_T13RRR : checkPredUC T12 2 T13RRR = true := by decide +kernel
theorem step_uc_6_pred_T13RR : checkPredUC T12 2 T13RR = true :=
  checkPredUC_node (by decide +kernel) step_uc_6_pred_T13RRL step_uc_6_pred_T13RRR
theorem step_uc_6_pred_T13R : checkPredUC T12 2 T13R = true :=
  checkPredUC_node (by decide +kernel) step_uc_6_pred_T13RL step_uc_6_pred_T13RR
theorem step_uc_6_pred_T13 : checkPredUC T12 2 T13 = true :=
  checkPredUC_node (by decide +kernel) step_uc_6_pred_T13L step_uc_6_pred_T13R
theorem step_uc_6_pred : checkPredUC T12 2 T13 = true := step_uc_6_pred_T13

theorem step_v_6_sorted_mass :
    checkSortedMass safeFinal T14 (sumOutV true 1 T13) = true := by decide +kernel

theorem step_v_6_pred_T14LL : checkPredV T13 true 1 T14LL = true := by decide +kernel
theorem step_v_6_pred_T14LR : checkPredV T13 true 1 T14LR = true := by decide +kernel
theorem step_v_6_pred_T14L : checkPredV T13 true 1 T14L = true :=
  checkPredV_node (by decide +kernel) step_v_6_pred_T14LL step_v_6_pred_T14LR
theorem step_v_6_pred_T14RL : checkPredV T13 true 1 T14RL = true := by decide +kernel
theorem step_v_6_pred_T14RR : checkPredV T13 true 1 T14RR = true := by decide +kernel
theorem step_v_6_pred_T14R : checkPredV T13 true 1 T14R = true :=
  checkPredV_node (by decide +kernel) step_v_6_pred_T14RL step_v_6_pred_T14RR
theorem step_v_6_pred_T14 : checkPredV T13 true 1 T14 = true :=
  checkPredV_node (by decide +kernel) step_v_6_pred_T14L step_v_6_pred_T14R
theorem step_v_6_pred : checkPredV T13 true 1 T14 = true := step_v_6_pred_T14

noncomputable def csR : List Nat :=
  let q (a b c d e f g h : Nat) := a+8*(b+8*(f+8*(c+8*(d+8*(h+8*(e+8*g))))))
  let r := range
  (r 8).flatMap fun a => (r (8-a)).flatMap fun b => (r (8-a-b)).flatMap fun c => let d:=7-a-b-c; (r 3).flatMap fun x => (r 3).flatMap fun y => let e:=x % 2; let g:=x/2; let f:=y % 2; let h:=y/2; let k:=q a b c d e f g h; if e+f≤d ∧ g+h≤a ∧ a+e+f≤d+1 ∧ d+g+h≤a+1 ∧ k≤q a c b d f e h g ∧ k≤q d c b a g h e f ∧ k≤q d b c a h g f e then [k] else []

theorem csR_lt : csR.all (fun k => Nat.blt k 134217728) = true := by decide +kernel
theorem csR_pack : csR.foldl (fun a k => a * 3155000000 + T14.get k) 0 = 34575013192525133110760998591855155419816662186879511903108868748509697088697948502284711800301988790098648093071771601322456301247396854936453979515091117231660160569368724149627300161522180516017671440767732000885829985390003642032617921689086477748038621710160493914761164873460891721043488994043481675875104126781308945537286684588215326858381878197899899522885004082494348504223459062835164188488166487744957518291509246891541863691414155719652931465546179438483114452303270547382302096355721853880434575407957612978203911537811188519176118605236333077709989929421541288235709266103859072883110975401903523331105036 := by decide +kernel
theorem csR_bound : csR.all (fun k => Nat.blt (T14.get k) 3155000000) = true := by decide +kernel

end A179967H0Cert
