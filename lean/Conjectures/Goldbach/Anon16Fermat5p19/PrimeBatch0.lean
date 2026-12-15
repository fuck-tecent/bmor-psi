import Conjectures.Goldbach.Anon16Fermat5p19.PrimeFast

namespace Fermat519.Analytic
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch0 : groupScore 2 514 = 125502445 := by rw [group_fast_eq]; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch1 : groupScore 514 1026 = 6819498 := by rw [group_fast_eq]; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch2 : groupScore 1026 1538 = 3157461 := by rw [group_fast_eq]; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch3 : groupScore 1538 2050 = 1801575 := by rw [group_fast_eq]; decide +kernel
end Fermat519.Analytic
