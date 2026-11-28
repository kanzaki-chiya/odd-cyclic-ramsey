module

public import CyclicRamsey.CyclicTuran
public import CyclicRamsey.LThreeAux

@[expose] public section

namespace CyclicRamsey

theorem l_three_odd {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin (2 * k + 1))) :
    HasRedNM G k ∨ HasBlueMP G 3 := by
  classical
  by_contra h
  obtain ⟨hred, hblue⟩ := not_or.mp h
  have h1 : G.edgeFinset.card ≤ (k - 1) * (2 * k + 1) :=
    cyclic_turan hk (by omega) G hred
  have h2 : Gᶜ.edgeFinset.card ≤ k := by
    have := blue_edge_card_le G hblue
    omega
  have htot : 2 * (G.edgeFinset.card + Gᶜ.edgeFinset.card) = (2 * k + 1) * (2 * k) := by
    simpa using twice_card_edgeFinset_add_compl G
  have hprod : (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) := by ring
  have hsum : G.edgeFinset.card + Gᶜ.edgeFinset.card = k * (2 * k + 1) := by omega
  have hdiff : (k - 1) * (2 * k + 1) + (2 * k + 1) = k * (2 * k + 1) := by
    cases k with
    | zero => omega
    | succ m =>
      change m * (2 * (m + 1) + 1) + (2 * (m + 1) + 1) = (m + 1) * (2 * (m + 1) + 1)
      ring
  omega

theorem l_three_even {k : ℕ} (hk : 1 ≤ k) (heven : k % 2 = 0)
    (G : SimpleGraph (Fin (2 * k))) :
    HasRedNM G k ∨ HasBlueMP G 3 := by
  classical
  by_contra h
  obtain ⟨hred, hblue⟩ := not_or.mp h
  have : NeZero (2 * k) := ⟨by omega⟩
  refine no_matching_covering_odd_fibers hk heven Gᶜ (blue_degree_le_one G hblue) ?_
  intro s hs
  have hs_odd : s.val % 2 = 1 := (Finset.mem_filter.mp hs).2
  have htop : (edgeFiber (⊤ : SimpleGraph (Fin (2 * k))) s).card = k :=
    card_edgeFiber_top_odd hs_odd
  have hred_fib : (edgeFiber G s).card ≤ k - 1 :=
    card_filter_add_eq_le hk G hred edgeSumFin edgeSumFin_mk s
  have hadd : (edgeFiber G s).card + (edgeFiber Gᶜ s).card =
      (edgeFiber (⊤ : SimpleGraph (Fin (2 * k))) s).card :=
    card_edgeFiber_add_compl G s
  omega

theorem upper_bound_l_three (k : ℕ) (hk : 1 ≤ k) : UpperBound k 3 := by
  unfold UpperBound
  by_cases hp : k % 2 = 1
  · have hb : ramseyBound k 3 = 2 * k + 1 := by
      simp [ramseyBound, hp]
      omega
    rw [hb]
    exact l_three_odd hk
  · have heven : k % 2 = 0 := by omega
    have hb : ramseyBound k 3 = 2 * k := by
      simp [ramseyBound, hp]
      omega
    rw [hb]
    exact l_three_even hk heven

end CyclicRamsey
