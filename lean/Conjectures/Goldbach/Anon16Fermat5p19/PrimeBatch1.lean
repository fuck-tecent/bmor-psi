import Conjectures.Goldbach.Anon16Fermat5p19.PrimeFast

namespace Fermat519.Analytic
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch4 : groupScore 2050 2562 = 1158185 := by rw [group_fast_eq]; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch5 : groupScore 2562 3074 = 809870 := by rw [group_fast_eq]; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch6 : groupScore 3074 3586 = 589092 := by rw [group_fast_eq]; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch7 : groupScore 3586 4098 = 442029 := by rw [group_fast_eq]; decide +kernel
end Fermat519.Analytic
