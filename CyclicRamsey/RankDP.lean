module

public import CyclicRamsey.CyclicApi
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace CyclicRamsey

/- A path with q edges, read from the cut a, and ending at v. -/
def CutPath {N : ℕ} (G : SimpleGraph (Fin N)) (a : Fin N)
    (q : ℕ) (v : Fin N) : Prop :=
  ∃ f : Fin (q + 1) → Fin N,
    StrictMono (fun i => cyclicDist a (f i)) ∧
    f ⟨q, by omega⟩ = v ∧
    ∀ i : Fin q, Gᶜ.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)

theorem cutPath_zero {N : ℕ} (G : SimpleGraph (Fin N)) (a v : Fin N) :
    CutPath G a 0 v := by
  refine ⟨fun _ => v, ?_, rfl, ?_⟩
  · intro i j hij
    have := i.isLt
    have := j.isLt
    change i.val < j.val at hij
    omega
  · intro i
    exact Fin.elim0 i

theorem isCyclicOrdered_of_cut {m N : ℕ} (hm : 0 < m)
    (a : Fin N) {f : Fin m → Fin N}
    (hf : StrictMono (fun i => cyclicDist a (f i))) : IsCyclicOrdered f := by
  have hN : N ≠ 0 := by have := a.isLt; omega
  let : NeZero N := ⟨hN⟩
  have hs : StrictMono (fun i => f i - a) := by
    intro i j hij
    change (f i - a).val < (f j - a).val
    have hh := hf hij
    simpa only [cyclicDist_eq_sub] using hh
  have hc := isCyclicOrdered_of_strictMono hm hs
  have ht := (isCyclicOrdered_add_iff (fun i => f i - a) a).mpr hc
  simpa only [sub_add_cancel] using ht

theorem cutPath_hasBlueMP {N q : ℕ} {G : SimpleGraph (Fin N)}
    {a v : Fin N} (h : CutPath G a q v) : HasBlueMP G (q + 1) := by
  obtain ⟨f, hf, _, he⟩ := h
  refine ⟨f, isCyclicOrdered_of_cut (by omega) a hf, ?_⟩
  intro i
  exact he ⟨i.val, by have := i.isLt; omega⟩

theorem cutPath_extend {N q : ℕ} {G : SimpleGraph (Fin N)}
    {a u v : Fin N} (h : CutPath G a q u)
    (huv : cyclicDist a u < cyclicDist a v) (he : Gᶜ.Adj u v) :
    CutPath G a (q + 1) v := by
  obtain ⟨f, hf, hlast, hedges⟩ := h
  let f' : Fin (q + 1 + 1) → Fin N := fun i =>
    if hi : i.val < q + 1 then f ⟨i.val, hi⟩ else v
  have hold (i : Fin (q + 1 + 1)) (hi : i.val < q + 1) :
      f' i = f ⟨i.val, hi⟩ := by
    dsimp only [f']
    exact dite_eq_left hi
  have hnew (i : Fin (q + 1 + 1)) (hi : ¬ i.val < q + 1) :
      f' i = v := by
    dsimp only [f']
    exact dite_eq_right hi
  refine ⟨f', ?_, ?_, ?_⟩
  · intro i j hij
    change cyclicDist a (f' i) < cyclicDist a (f' j)
    have hi : i.val < q + 1 := by
      have := j.isLt
      change i.val < j.val at hij
      omega
    rw [hold i hi]
    by_cases hj : j.val < q + 1
    · rw [hold j hj]
      exact hf hij
    · rw [hnew j hj]
      have hle : (⟨i.val, hi⟩ : Fin (q + 1)) ≤ ⟨q, by omega⟩ := by
        change i.val ≤ q
        omega
      have hb := hf.monotone hle
      rw [hlast] at hb
      exact lt_of_le_of_lt hb huv
  · simp [f']
  · intro i
    have hi : i.val < q + 1 := i.isLt
    rw [hold _ hi]
    by_cases hq : i.val < q
    · rw [hold _ (show i.val + 1 < q + 1 by omega)]
      exact hedges ⟨i.val, hq⟩
    · have hie : i.val = q := by omega
      rw [hnew _ (show ¬ i.val + 1 < q + 1 by omega)]
      have hfin : (⟨i.val, hi⟩ : Fin (q + 1)) = ⟨q, by omega⟩ := by
        apply Fin.ext
        exact hie
      rw [hfin, hlast]
      exact he

def RankCertificate {N : ℕ} (G : SimpleGraph (Fin N)) (ℓ : ℕ)
    (r : Fin N → Fin N → Fin (ℓ - 1)) : Prop :=
  ∀ a u v, cyclicDist a u < cyclicDist a v → Gᶜ.Adj u v → r a u < r a v

theorem exists_rank_certificate {N ℓ : ℕ} (G : SimpleGraph (Fin N))
    (hℓ : 3 ≤ ℓ) (hblue : ¬ HasBlueMP G ℓ) :
    ∃ r : Fin N → Fin N → Fin (ℓ - 1), RankCertificate G ℓ r := by
  classical
  let S (a v : Fin N) : Finset ℕ :=
    (Finset.range ℓ).filter (fun q => CutPath G a q v)
  have hne (a v : Fin N) : (S a v).Nonempty := by
    refine ⟨0, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, cutPath_zero G a v⟩
  let d (a v : Fin N) : ℕ := (S a v).max' (hne a v)
  have hdmem (a v : Fin N) : d a v ∈ S a v := Finset.max'_mem _ _
  have hdpath (a v : Fin N) : CutPath G a (d a v) v :=
    (Finset.mem_filter.mp (hdmem a v)).2
  have hdlt (a v : Fin N) : d a v < ℓ - 1 := by
    have hb : d a v < ℓ := Finset.mem_range.mp (Finset.mem_filter.mp (hdmem a v)).1
    have hn : d a v ≠ ℓ - 1 := by
      intro heq
      have hp := cutPath_hasBlueMP (hdpath a v)
      have he : d a v + 1 = ℓ := by omega
      exact hblue (he ▸ hp)
    omega
  refine ⟨fun a v => ⟨d a v, hdlt a v⟩, ?_⟩
  intro a u v huv he
  change d a u < d a v
  have hp : CutPath G a (d a u + 1) v := cutPath_extend (hdpath a u) huv he
  have hm : d a u + 1 ∈ S a v := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := hdlt a u; omega, hp⟩
  have hh : d a u + 1 ≤ d a v := Finset.le_max' _ _ hm
  omega

theorem rank_certificate_no_blue {N ℓ : ℕ} {G : SimpleGraph (Fin N)}
    {r : Fin N → Fin N → Fin (ℓ - 1)} (hr : RankCertificate G ℓ r) :
    ¬ HasBlueMP G ℓ := by
  cases ℓ with
  | zero =>
    rintro ⟨f, ⟨hm, _⟩, _⟩
    omega
  | succ L =>
    rintro ⟨f, ⟨hm, hf⟩, he⟩
    let a : Fin N := f ⟨0, hm⟩
    have hs : StrictMono (fun i => r a (f i)) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      apply hr a (f i.castSucc) (f i.succ)
      · exact hf (by change i.val < i.val + 1; omega)
      · exact he i
    have hc := Fintype.card_le_of_injective (fun i => r a (f i)) hs.injective
    simp only [Fintype.card_fin] at hc
    omega


end CyclicRamsey
