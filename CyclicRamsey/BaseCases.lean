module

public import CyclicRamsey.CyclicApi
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace CyclicRamsey

def pairMap {N : ℕ} (u v : Fin N) (i : Fin 2) : Fin N :=
  if i.val = 0 then u else v

theorem pairMap_strictMono {N : ℕ} {u v : Fin N} (huv : u < v) :
    StrictMono (pairMap u v) := by
  intro i j hij
  have hi : i.val = 0 := by have := i.isLt; have := j.isLt; change i.val < j.val at hij; omega
  have hj : j.val = 1 := by have := i.isLt; have := j.isLt; change i.val < j.val at hij; omega
  simpa [pairMap, hi, hj] using huv

theorem hasRedNM_one_of_lt {N : ℕ} {G : SimpleGraph (Fin N)}
    {u v : Fin N} (huv : u < v) (he : G.Adj u v) : HasRedNM G 1 := by
  refine ⟨pairMap u v, isCyclicOrdered_of_strictMono (by decide) (pairMap_strictMono huv), ?_⟩
  intro i
  have hi : i.val = 0 := by have := i.isLt; omega
  simpa [nmLeft, nmRight, pairMap, hi] using he

theorem hasRedNM_one_of_adj {N : ℕ} {G : SimpleGraph (Fin N)}
    {u v : Fin N} (he : G.Adj u v) : HasRedNM G 1 := by
  rcases lt_or_gt_of_ne he.ne with huv | hvu
  · exact hasRedNM_one_of_lt huv he
  · exact hasRedNM_one_of_lt hvu he.symm

theorem base_k_one (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (G : SimpleGraph (Fin ℓ)) :
    HasRedNM G 1 ∨ HasBlueMP G ℓ := by
  classical
  by_cases he : ∃ u v, G.Adj u v
  · obtain ⟨u, v, he⟩ := he
    exact Or.inl (hasRedNM_one_of_adj he)
  · right
    refine ⟨id, isCyclicOrdered_of_strictMono (by omega) (fun _ _ h => h), ?_⟩
    intro i
    refine ⟨?_, ?_⟩
    · intro h
      have hh := congrArg Fin.val h
      simp [mpLeft, mpRight] at hh
    · intro h
      exact he ⟨_, _, h⟩

theorem ramseyBound_odd (m ℓ : ℕ) (hm : 1 ≤ m) :
    ramseyBound (2 * m - 1) ℓ = (2 * m - 1) * (ℓ - 1) + 1 := by
  have hp : (2 * m - 1) % 2 = 1 := by omega
  simp [ramseyBound, hp]

theorem ramseyBound_even (m ℓ : ℕ) :
    ramseyBound (2 * m) ℓ = (2 * m - 1) * (ℓ - 1) + 2 := by
  have hp : (2 * m) % 2 = 0 := by omega
  simp [ramseyBound, hp]

theorem base_upper_one (ℓ : ℕ) (hℓ : 3 ≤ ℓ) : UpperBound 1 ℓ := by
  have hb : ramseyBound 1 ℓ = ℓ := by simp [ramseyBound]; omega
  unfold UpperBound
  rw [hb]
  exact base_k_one ℓ hℓ

theorem tight_2_3 :
    ¬ HasRedNM (⊤ : SimpleGraph (Fin 3)) 2 ∧
    ¬ HasBlueMP (⊤ : SimpleGraph (Fin 3)) 3 := by
  constructor
  · rintro ⟨f, hf, _⟩
    have hc := hf.card_le
    norm_num at hc
  · rintro ⟨f, _, he⟩
    simpa using he ⟨0, by decide⟩


end CyclicRamsey
