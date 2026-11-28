module

public import CyclicRamsey.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

namespace CyclicRamsey

theorem IsCyclicOrdered.injective {m N : ℕ} {f : Fin m → Fin N}
    (hf : IsCyclicOrdered f) : Function.Injective f := by
  obtain ⟨hm, hf⟩ := hf
  intro i j hij
  exact hf.injective (by rw [hij])

theorem IsCyclicOrdered.card_le {m N : ℕ} {f : Fin m → Fin N}
    (hf : IsCyclicOrdered f) : m ≤ N := by
  simpa using Fintype.card_le_of_injective f hf.injective

theorem hasRedNM_card_le {N k : ℕ} {G : SimpleGraph (Fin N)}
    (h : HasRedNM G k) : 2 * k ≤ N := by
  obtain ⟨f, hf, _⟩ := h
  exact hf.card_le

theorem hasBlueMP_card_le {N ℓ : ℕ} {G : SimpleGraph (Fin N)}
    (h : HasBlueMP G ℓ) : ℓ ≤ N := by
  obtain ⟨f, hf, _⟩ := h
  exact hf.card_le

theorem not_hasRedNM_zero {N : ℕ} (G : SimpleGraph (Fin N)) : ¬ HasRedNM G 0 := by
  rintro ⟨f, ⟨hm, _⟩, _⟩
  omega

theorem cyclicDist_eq_sub {N : ℕ} (a b : Fin N) :
    cyclicDist a b = (b - a).val := by
  rw [Fin.sub_def]
  change (b.val + N - a.val) % N = (N - a.val + b.val) % N
  have := a.isLt
  congr 1
  omega

theorem isCyclicOrdered_of_strictMono {m N : ℕ} (hm : 0 < m)
    {f : Fin m → Fin N} (hf : StrictMono f) : IsCyclicOrdered f := by
  let z : Fin m := ⟨0, hm⟩
  have hle (i : Fin m) : (f z).val ≤ (f i).val := by
    exact hf.monotone (show z ≤ i from Nat.zero_le _)
  have hdist (i : Fin m) : cyclicDist (f z) (f i) = (f i).val - (f z).val := by
    have hi := (f i).isLt
    have hzi := hle i
    unfold cyclicDist
    rw [show (f i).val + N - (f z).val = ((f i).val - (f z).val) + N by omega]
    simp [Nat.mod_eq_of_lt (show (f i).val - (f z).val < N by omega)]
  refine ⟨hm, ?_⟩
  intro i j hij
  change cyclicDist (f z) (f i) < cyclicDist (f z) (f j)
  rw [hdist, hdist]
  have hlt : (f i).val < (f j).val := hf hij
  have hlo := hle i
  omega

theorem isCyclicOrdered_add_iff {m N : ℕ} [NeZero N]
    (f : Fin m → Fin N) (a : Fin N) :
    IsCyclicOrdered (fun i => f i + a) ↔ IsCyclicOrdered f := by
  simp only [IsCyclicOrdered, cyclicDist_eq_sub, add_sub_add_right_eq_sub]

def shiftGraph {N : ℕ} (G : SimpleGraph (Fin N)) (a : Fin N) : SimpleGraph (Fin N) :=
  SimpleGraph.comap (fun x => x + a) G

theorem hasRedNM_shift_iff {N k : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) (a : Fin N) :
    HasRedNM (shiftGraph G a) k ↔ HasRedNM G k := by
  constructor
  · rintro ⟨f, hf, he⟩
    refine ⟨fun i => f i + a, (isCyclicOrdered_add_iff f a).mpr hf, ?_⟩
    exact he
  · rintro ⟨f, hf, he⟩
    refine ⟨fun i => f i - a, ?_, ?_⟩
    · simpa only [sub_eq_add_neg] using (isCyclicOrdered_add_iff f (-a)).mpr hf
    · intro i
      simpa [shiftGraph] using he i

theorem hasBlueMP_shift_iff {N ℓ : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) (a : Fin N) :
    HasBlueMP (shiftGraph G a) ℓ ↔ HasBlueMP G ℓ := by
  constructor
  · rintro ⟨f, hf, he⟩
    refine ⟨fun i => f i + a, (isCyclicOrdered_add_iff f a).mpr hf, ?_⟩
    intro i
    simpa [shiftGraph, SimpleGraph.compl_adj] using he i
  · rintro ⟨f, hf, he⟩
    refine ⟨fun i => f i - a, ?_, ?_⟩
    · simpa only [sub_eq_add_neg] using (isCyclicOrdered_add_iff f (-a)).mpr hf
    · intro i
      simpa [shiftGraph, SimpleGraph.compl_adj] using he i

def revIdx {m : ℕ} (i : Fin m) : Fin m :=
  ⟨m - 1 - i.val, by have := i.isLt; omega⟩

@[simp] theorem revIdx_revIdx {m : ℕ} (i : Fin m) : revIdx (revIdx i) = i := by
  apply Fin.ext
  simp only [revIdx]
  have := i.isLt
  omega

theorem revIdx_strictAnti {m : ℕ} : StrictAnti (@revIdx m) := by
  intro i j hij
  change m - 1 - j.val < m - 1 - i.val
  change i.val < j.val at hij
  have := i.isLt
  have := j.isLt
  omega

theorem isCyclicOrdered_neg_rev {m N : ℕ} [NeZero N]
    {f : Fin m → Fin N} (hf : IsCyclicOrdered f) :
    IsCyclicOrdered (fun i => -f (revIdx i)) := by
  obtain ⟨hm, hmono⟩ := hf
  let z : Fin m := ⟨0, hm⟩
  let t : Fin m := revIdx z
  let r : Fin m → Fin N := fun i => f i - f z
  have hr : StrictMono (fun i => (r i).val) := by
    simpa only [r, z, cyclicDist_eq_sub] using hmono
  have hle (i : Fin m) : revIdx i ≤ t := by
    change m - 1 - i.val ≤ m - 1 - 0
    omega
  have hd (i : Fin m) :
      cyclicDist (-f t) (-f (revIdx i)) = (r t).val - (r (revIdx i)).val := by
    rw [cyclicDist_eq_sub]
    have he : -f (revIdx i) - -f t = r t - r (revIdx i) := by
      dsimp [r]
      abel
    rw [he]
    exact Fin.sub_val_of_le (hr.monotone (hle i))
  refine ⟨hm, ?_⟩
  intro i j hij
  change cyclicDist (-f t) (-f (revIdx i)) < cyclicDist (-f t) (-f (revIdx j))
  rw [hd, hd]
  have hlt := hr (revIdx_strictAnti hij)
  have hb := hr.monotone (hle i)
  change (r (revIdx j)).val < (r (revIdx i)).val at hlt
  change (r (revIdx i)).val ≤ (r t).val at hb
  omega

theorem isCyclicOrdered_neg_rev_iff {m N : ℕ} [NeZero N]
    (f : Fin m → Fin N) :
    IsCyclicOrdered (fun i => -f (revIdx i)) ↔ IsCyclicOrdered f := by
  constructor
  · intro h
    simpa only [revIdx_revIdx, neg_neg] using isCyclicOrdered_neg_rev h
  · exact isCyclicOrdered_neg_rev

@[simp] theorem revIdx_nmLeft {k : ℕ} (i : Fin k) :
    revIdx (nmLeft i) = nmRight i := by rfl

@[simp] theorem revIdx_nmRight {k : ℕ} (i : Fin k) :
    revIdx (nmRight i) = nmLeft i := by
  simpa only [revIdx_nmLeft] using revIdx_revIdx (nmLeft i)

@[simp] theorem revIdx_mpLeft {ℓ : ℕ} (i : Fin (ℓ - 1)) :
    revIdx (mpLeft i) = mpRight (revIdx i) := by
  apply Fin.ext
  simp only [revIdx, mpLeft, mpRight]
  have := i.isLt
  omega

@[simp] theorem revIdx_mpRight {ℓ : ℕ} (i : Fin (ℓ - 1)) :
    revIdx (mpRight i) = mpLeft (revIdx i) := by
  apply Fin.ext
  simp only [revIdx, mpLeft, mpRight]
  have := i.isLt
  omega

def reflectGraph {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N)) : SimpleGraph (Fin N) :=
  SimpleGraph.comap (fun x => -x) G

theorem hasRedNM_reflect_iff {N k : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) :
    HasRedNM (reflectGraph G) k ↔ HasRedNM G k := by
  constructor
  · rintro ⟨f, hf, he⟩
    refine ⟨fun i => -f (revIdx i), isCyclicOrdered_neg_rev hf, ?_⟩
    intro i
    simpa [reflectGraph] using (he i).symm
  · rintro ⟨f, hf, he⟩
    refine ⟨fun i => -f (revIdx i), isCyclicOrdered_neg_rev hf, ?_⟩
    intro i
    simpa [reflectGraph] using (he i).symm

theorem hasBlueMP_reflect_iff {N ℓ : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) :
    HasBlueMP (reflectGraph G) ℓ ↔ HasBlueMP G ℓ := by
  constructor
  · rintro ⟨f, hf, he⟩
    refine ⟨fun i => -f (revIdx i), isCyclicOrdered_neg_rev hf, ?_⟩
    intro i
    simpa [reflectGraph, SimpleGraph.compl_adj] using (he (revIdx i)).symm
  · rintro ⟨f, hf, he⟩
    refine ⟨fun i => -f (revIdx i), isCyclicOrdered_neg_rev hf, ?_⟩
    intro i
    simpa [reflectGraph, SimpleGraph.compl_adj] using (he (revIdx i)).symm


end CyclicRamsey
