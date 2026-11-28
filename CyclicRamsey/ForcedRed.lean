module

public import CyclicRamsey.RankDP

@[expose] public section

namespace CyclicRamsey

def forcedRed {N L : ℕ} (r : Fin N → Fin N → Fin L) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ ∃ a,
    (cyclicDist a u < cyclicDist a v ∧ r a v ≤ r a u) ∨
    (cyclicDist a v < cyclicDist a u ∧ r a u ≤ r a v)
  symm := by
    constructor
    intro u v h
    obtain ⟨hne, a, h⟩ := h
    exact ⟨hne.symm, a, h.symm⟩
  loopless := by
    constructor
    intro u h
    exact h.1 rfl

theorem forcedRed_le {N ℓ : ℕ} {G : SimpleGraph (Fin N)}
    {r : Fin N → Fin N → Fin (ℓ - 1)} (hr : RankCertificate G ℓ r) :
    forcedRed r ≤ G := by
  intro u v h
  classical
  by_contra he
  have hb : Gᶜ.Adj u v := ⟨h.1, he⟩
  obtain ⟨_, a, h | h⟩ := h
  · exact (not_le_of_gt (hr a u v h.1 hb)) h.2
  · exact (not_le_of_gt (hr a v u h.1 hb.symm)) h.2

theorem forcedRed_certificate {N ℓ : ℕ}
    (r : Fin N → Fin N → Fin (ℓ - 1)) : RankCertificate (forcedRed r) ℓ r := by
  intro a u v huv hb
  by_contra hn
  exact hb.2 ⟨hb.1, a, Or.inl ⟨huv, le_of_not_gt hn⟩⟩

theorem forcedRed_no_blue {N ℓ : ℕ}
    (r : Fin N → Fin N → Fin (ℓ - 1)) : ¬ HasBlueMP (forcedRed r) ℓ :=
  rank_certificate_no_blue (forcedRed_certificate r)

theorem HasRedNM.mono {N k : ℕ} {G H : SimpleGraph (Fin N)}
    (hGH : G ≤ H) (h : HasRedNM G k) : HasRedNM H k := by
  obtain ⟨f, hf, he⟩ := h
  exact ⟨f, hf, fun i => hGH (he i)⟩

theorem upperBound_iff_rank_extraction (k ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    UpperBound k ℓ ↔
    ∀ r : Fin (ramseyBound k ℓ) → Fin (ramseyBound k ℓ) → Fin (ℓ - 1),
      HasRedNM (forcedRed r) k := by
  constructor
  · intro h r
    exact (h (forcedRed r)).resolve_right (forcedRed_no_blue r)
  · intro h G
    classical
    by_cases hb : HasBlueMP G ℓ
    · exact Or.inr hb
    · obtain ⟨r, hr⟩ := exists_rank_certificate G hℓ hb
      exact Or.inl ((h r).mono (forcedRed_le hr))

def BlueSaturated {N : ℕ} (G : SimpleGraph (Fin N)) (ℓ : ℕ) : Prop :=
  ¬ HasBlueMP G ℓ ∧
    ∀ H : SimpleGraph (Fin N), H ≤ G → ¬ HasBlueMP H ℓ → H = G

theorem saturated_eq_forcedRed {N ℓ : ℕ} {G : SimpleGraph (Fin N)}
    {r : Fin N → Fin N → Fin (ℓ - 1)}
    (hG : BlueSaturated G ℓ) (hr : RankCertificate G ℓ r) :
    forcedRed r = G :=
  hG.2 _ (forcedRed_le hr) (forcedRed_no_blue r)

end CyclicRamsey
