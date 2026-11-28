module

public import CyclicRamsey.CyclicApi
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace CyclicRamsey

/-- The shorter of the two clockwise arc distances. -/
def edgeDistance {N : ℕ} (u v : Fin N) : ℕ :=
  min (cyclicDist u v) (cyclicDist v u)

/-- Four vertices in clockwise order: 0, 1, 5, 7 in `Fin 10`. -/
def distanceRegressionMap (i : Fin 4) : Fin 10 :=
  if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 5 else 7

theorem distanceRegressionMap_ordered : IsCyclicOrdered distanceRegressionMap := by
  exact ⟨by decide, by decide⟩

theorem distanceRegression_outer :
    edgeDistance (distanceRegressionMap 0) (distanceRegressionMap 3) = 3 := by
  decide

theorem distanceRegression_inner :
    edgeDistance (distanceRegressionMap 1) (distanceRegressionMap 2) = 4 := by
  decide

def distanceRegressionRed : SimpleGraph (Fin 10) :=
  SimpleGraph.fromRel (fun u v => (u = 0 ∧ v = 7) ∨ (u = 1 ∧ v = 5))

theorem distanceRegression_nm : HasRedNM distanceRegressionRed 2 := by
  refine ⟨distanceRegressionMap, distanceRegressionMap_ordered, ?_⟩
  unfold distanceRegressionRed
  decide

/-- Being nested in cyclic order does not make the inner edge shorter. -/
theorem nested_edge_distance_need_not_decrease :
    ∃ f : Fin 4 → Fin 10, IsCyclicOrdered f ∧
      edgeDistance (f 0) (f 3) = 3 ∧ edgeDistance (f 1) (f 2) = 4 := by
  exact ⟨distanceRegressionMap, distanceRegressionMap_ordered,
    distanceRegression_outer, distanceRegression_inner⟩

end CyclicRamsey

#print axioms CyclicRamsey.distanceRegressionMap_ordered
#print axioms CyclicRamsey.distanceRegression_nm
#print axioms CyclicRamsey.nested_edge_distance_need_not_decrease
