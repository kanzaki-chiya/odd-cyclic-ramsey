module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.Basic

@[expose] public section

namespace CyclicRamsey

def cyclicDist {N : ℕ} (a b : Fin N) : ℕ :=
  (b.val + N - a.val) % N

def IsCyclicOrdered {m N : ℕ} (f : Fin m → Fin N) : Prop :=
  ∃ hm : 0 < m, StrictMono (fun i => cyclicDist (f ⟨0, hm⟩) (f i))

def nmLeft {k : ℕ} (i : Fin k) : Fin (2 * k) :=
  ⟨i.val, by have := i.isLt; omega⟩

def nmRight {k : ℕ} (i : Fin k) : Fin (2 * k) :=
  ⟨2 * k - 1 - i.val, by have := i.isLt; omega⟩

def mpLeft {ℓ : ℕ} (i : Fin (ℓ - 1)) : Fin ℓ :=
  ⟨i.val, by have := i.isLt; omega⟩

def mpRight {ℓ : ℕ} (i : Fin (ℓ - 1)) : Fin ℓ :=
  ⟨i.val + 1, by have := i.isLt; omega⟩

def HasRedNM {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) : Prop :=
  ∃ f : Fin (2 * k) → Fin N, IsCyclicOrdered f ∧
    ∀ i : Fin k, G.Adj (f (nmLeft i)) (f (nmRight i))

def HasBlueMP {N : ℕ} (G : SimpleGraph (Fin N)) (ℓ : ℕ) : Prop :=
  ∃ f : Fin ℓ → Fin N, IsCyclicOrdered f ∧
    ∀ i : Fin (ℓ - 1), Gᶜ.Adj (f (mpLeft i)) (f (mpRight i))

def ramseyBound (k ℓ : ℕ) : ℕ :=
  if k % 2 = 1 then k * (ℓ - 1) + 1 else (k - 1) * (ℓ - 1) + 2

def UpperBound (k ℓ : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin (ramseyBound k ℓ)), HasRedNM G k ∨ HasBlueMP G ℓ

def Conjecture432Upper : Prop :=
  ∀ k ℓ : ℕ, 1 ≤ k → 3 ≤ ℓ → UpperBound k ℓ


end CyclicRamsey
