module

public import Reinhardt16

public section

/-! The main theorem is proved in Reinhardt16.Statement and re-exported here.
The numerical bounds below use the same polynomial and isolating interval. -/

namespace A16
open Real Finset
open scoped Fin.CommRing ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The exact perimeter lies between consecutive rationals with denominator 10^90. -/
theorem reinhardt_perimeter_bounds :
    let root := fun c : ℝ => c ∈ Set.Ioo (0.9808:ℝ) 0.9809 ∧
      4096*c^12 - 2048*c^11 - 12288*c^10 + 6656*c^9 + 12800*c^8 - 7680*c^7
      - 4992*c^6 + 3680*c^5 + 192*c^4 - 592*c^3 + 192*c^2 - 14*c - 1 = 0
    ∀ c, root c →
    let s := √(2-2*c)
    3.135287888088616366393736828122257700373794430424413848424528355330621292721269389513997858 < 16 * s ∧
    16 * s < 3.135287888088616366393736828122257700373794430424413848424528355330621292721269389513997859 := by
  intro root c hc
  have he : c = cStar := root_exists.unique hc root_spec
  subst c
  exact perimeter_bracket

end
end A16
