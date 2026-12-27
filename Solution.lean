module

public import Mathlib

/-!
# Solution to Erdős Problem 348

Formalization of Jesse Geneson, *Deletion thresholds and exponential examples for complete
sequences*, arXiv:2609.25107 (2026), Theorem 1.

Formalized by Gemini Neon.
-/

@[expose] public section

/-- The set of subset sums of a sequence `ℕ → M`, where repetition is allowed. -/
def subseqSums' {M : Type*} [AddCommMonoid M] (A : ℕ → M) : Set M :=
  {n | ∃ B : Finset ℕ, n = ∑ i ∈ B, A i}

/-- A sequence `A` is complete if every sufficiently large element of `M` is a sum of
(not necessarily distinct) terms of `A`. -/
def IsAddCompleteNatSeq' {M : Type*} [AddCommMonoid M] [Preorder M] (A : ℕ → M) : Prop :=
  ∀ᶠ k in Filter.atTop, k ∈ subseqSums' A

namespace Erdos348

def erdos_348.answer : Set (ℕ × ℕ) := {(m, n) : ℕ × ℕ | m < n ∧ m ≤ 1}

namespace Proof

/-! ### Section 1: Basic lemmas on `subseqSums'`, `IsAddCompleteNatSeq'`, and `updateFinset` -/

private lemma updateFinset_apply_zero (a : ℕ → ℕ) (s : Finset ℕ) (i : ℕ) :
    Function.updateFinset a s 0 i = if i ∈ s then 0 else a i := by
  classical
  by_cases hi : i ∈ s
  · simp [Function.updateFinset, hi]
  · simp [Function.updateFinset, hi]

private lemma sum_updateFinset_eq_sdiff (a : ℕ → ℕ) (s B : Finset ℕ) :
    ∑ i ∈ B, Function.updateFinset a s 0 i = ∑ i ∈ B \ s, a i := by
  classical
  calc ∑ i ∈ B, Function.updateFinset a s 0 i
      = ∑ i ∈ B, if i ∈ s then 0 else a i := by
          refine Finset.sum_congr rfl fun i _ => updateFinset_apply_zero a s i
    _ = ∑ i ∈ B.filter (fun i => i ∉ s), a i := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
    _ = ∑ i ∈ B \ s, a i := by
          congr 1; ext i; simp

private lemma disjoint_sdiff_left {s t : Finset ℕ} : Disjoint (s \ t) t :=
  Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2

private lemma mem_subseqSums'_updateFinset_iff (a : ℕ → ℕ) (s : Finset ℕ) (x : ℕ) :
    x ∈ subseqSums' (Function.updateFinset a s 0) ↔
      ∃ B : Finset ℕ, Disjoint B s ∧ x = ∑ i ∈ B, a i := by
  classical
  constructor
  · rintro ⟨B, rfl⟩
    refine ⟨B \ s, disjoint_sdiff_left, ?_⟩
    exact sum_updateFinset_eq_sdiff a s B
  · rintro ⟨B, hdisj, rfl⟩
    refine ⟨B, ?_⟩
    rw [sum_updateFinset_eq_sdiff, Finset.sdiff_eq_self_of_disjoint hdisj]

private lemma subseqSums'_updateFinset_anti {a : ℕ → ℕ} {s t : Finset ℕ} (hst : s ⊆ t) :
    subseqSums' (Function.updateFinset a t 0) ⊆ subseqSums' (Function.updateFinset a s 0) := by
  intro x hx
  rw [mem_subseqSums'_updateFinset_iff] at hx ⊢
  rcases hx with ⟨B, hdisj, rfl⟩
  exact ⟨B, Disjoint.mono_right hst hdisj, rfl⟩

private lemma isAddComplete_updateFinset_anti {a : ℕ → ℕ} {s t : Finset ℕ} (hst : s ⊆ t)
    (ht : IsAddCompleteNatSeq' (Function.updateFinset a t 0)) :
    IsAddCompleteNatSeq' (Function.updateFinset a s 0) :=
  ht.mono fun _ hx => subseqSums'_updateFinset_anti hst hx

private lemma isAddComplete_iff (a : ℕ → ℕ) :
    IsAddCompleteNatSeq' a ↔ ∃ T : ℕ, ∀ x ≥ T, x ∈ subseqSums' a :=
  Filter.eventually_atTop

private lemma not_isAddComplete_iff (a : ℕ → ℕ) :
    ¬ IsAddCompleteNatSeq' a ↔ ∀ N : ℕ, ∃ x ≥ N, x ∉ subseqSums' a := by
  rw [isAddComplete_iff]
  push Not
  rfl

private lemma exists_superset_card (s : Finset ℕ) {m : ℕ} (hm : s.card ≤ m) :
    ∃ t : Finset ℕ, s ⊆ t ∧ t.card = m := by
  classical
  induction m with
  | zero =>
    have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hm)
    exact ⟨∅, by simp [hs], rfl⟩
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h | h
    · exact ⟨s, Finset.Subset.rfl, h⟩
    · obtain ⟨t, hst, ht⟩ := ih (Nat.lt_succ_iff.mp h)
      obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset t
      exact ⟨insert u t, hst.trans (Finset.subset_insert u t),
        by rw [Finset.card_insert_of_notMem hu, ht]⟩

/-! ### Section 2: Constructions for `m = 0` (powers of 2) and `m = 1` (Fibonacci) -/

private lemma sum_pow_two_range (k : ℕ) :
    ∑ i ∈ Finset.range k, (2 : ℕ) ^ i = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega

private lemma pow_two_represents_lt (k : ℕ) :
    ∀ x < 2 ^ k, ∃ B ⊆ Finset.range k, x = ∑ i ∈ B, (2 : ℕ) ^ i := by
  induction k with
  | zero =>
    intro x hx
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp only [Finset.sum_empty]
    omega
  | succ k ih =>
    intro x hx
    by_cases hxk : x < 2 ^ k
    · obtain ⟨B, hB, rfl⟩ := ih x hxk
      exact ⟨B, hB.trans (Finset.range_mono (Nat.le_succ k)), rfl⟩
    · have hsub : x - 2 ^ k < 2 ^ k := by omega
      obtain ⟨B, hB, hBsum⟩ := ih (x - 2 ^ k) hsub
      have hkB : k ∉ B := fun hk => by have := Finset.mem_range.mp (hB hk); omega
      refine ⟨insert k B, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiB
        · exact Finset.mem_range.mpr (Nat.lt_succ_self i)
        · exact Finset.range_mono (Nat.le_succ k) (hB hiB)
      · rw [Finset.sum_insert hkB, ← hBsum]; omega

private lemma pow_two_complete : IsAddCompleteNatSeq' (fun k : ℕ => (2 : ℕ) ^ k) := by
  rw [isAddComplete_iff]
  refine ⟨0, fun x _ => ?_⟩
  have hlt : x < 2 ^ (x + 1) :=
    lt_trans (Nat.lt_succ_self x) (Nat.lt_two_pow_self (n := x + 1))
  obtain ⟨B, _, rfl⟩ := pow_two_represents_lt (x + 1) x hlt
  exact ⟨B, rfl⟩

private lemma pow_two_delete_one_incomplete (i : ℕ) :
    ¬ IsAddCompleteNatSeq' (Function.updateFinset (fun k : ℕ => (2 : ℕ) ^ k) {i} 0) := by
  classical
  rw [not_isAddComplete_iff]
  intro N
  refine ⟨(2 * N + 1) * 2 ^ i, ?_, ?_⟩
  · have h1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
    nlinarith
  · rw [mem_subseqSums'_updateFinset_iff]
    rintro ⟨B, hdisj, hsum⟩
    have hiB : i ∉ B := by
      simpa [Finset.disjoint_singleton_right] using hdisj
    set Blo := B.filter (fun j => j < i)
    set Bhi := B.filter (fun j => i < j)
    have hBsplit : B = Blo ∪ Bhi := by
      ext j
      simp only [Blo, Bhi, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj
        have hne : j ≠ i := fun h => hiB (h ▸ hj)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hj, h⟩
        · exact Or.inr ⟨hj, h⟩
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    have hdisj_lh : Disjoint Blo Bhi := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Blo, Bhi, Finset.mem_filter] at hj1 hj2
      omega
    have hlo_lt : ∑ j ∈ Blo, (2 : ℕ) ^ j < 2 ^ i := by
      have hsub : Blo ⊆ Finset.range i := fun j hj =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      have hle := Finset.sum_le_sum_of_subset (f := fun j => (2 : ℕ) ^ j) hsub
      rw [sum_pow_two_range] at hle
      have h1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
      omega
    have hhi_dvd : 2 ^ (i + 1) ∣ ∑ j ∈ Bhi, (2 : ℕ) ^ j := by
      refine Finset.dvd_sum fun j hj => ?_
      have hlt : i + 1 ≤ j := (Finset.mem_filter.mp hj).2
      exact Nat.pow_dvd_pow 2 hlt
    obtain ⟨q, hq⟩ := hhi_dvd
    have hsum' : (2 * N + 1) * 2 ^ i = (∑ j ∈ Blo, 2 ^ j) + 2 ^ (i + 1) * q := by
      rw [hsum, hBsplit, Finset.sum_union hdisj_lh, hq]
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    rw [hpow] at hsum'
    have hmod : ((2 * N + 1) * 2 ^ i) % (2 * 2 ^ i) = 2 ^ i := by
      have : (2 * N + 1) * 2 ^ i = 2 ^ i + (2 * 2 ^ i) * N := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      have h1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
      omega
    have hmod2 : ((∑ j ∈ Blo, 2 ^ j) + 2 * 2 ^ i * q) % (2 * 2 ^ i) = ∑ j ∈ Blo, 2 ^ j := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      omega
    rw [hsum', hmod2] at hmod
    omega

private def fibSeq (k : ℕ) : ℕ := Nat.fib (k + 1)

private lemma fibSeq_pos (k : ℕ) : 1 ≤ fibSeq k := by
  exact Nat.fib_pos.mpr (Nat.succ_pos k)

private lemma fibSeq_mono : Monotone fibSeq := fun _ _ h =>
  Nat.fib_mono (Nat.succ_le_succ h)

private lemma fibSeq_add_two (k : ℕ) : fibSeq (k + 2) = fibSeq (k + 1) + fibSeq k := by
  simp only [fibSeq, Nat.fib_add_two]
  omega

private lemma sum_fibSeq_range (k : ℕ) :
    ∑ i ∈ Finset.range k, fibSeq i = fibSeq (k + 1) - 1 := by
  induction k with
  | zero => simp [fibSeq]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, fibSeq_add_two]
    have h1 := fibSeq_pos (k + 1)
    omega

private lemma fibSeq_delete_one_represents (j k : ℕ) :
    ∀ x ≤ ∑ i ∈ (Finset.range k).erase j, fibSeq i,
      ∃ B ⊆ (Finset.range k).erase j, x = ∑ i ∈ B, fibSeq i := by
  induction k with
  | zero =>
    intro x hx
    simp only [Finset.range_zero, Finset.erase_empty, Finset.sum_empty, nonpos_iff_eq_zero] at hx
    exact ⟨∅, Finset.empty_subset _, by simp [hx]⟩
  | succ k ih =>
    intro x hx
    by_cases hkj : k = j
    · subst hkj
      have heq : (Finset.range (k + 1)).erase k = (Finset.range k).erase k := by
        ext i; simp only [Finset.mem_erase, Finset.mem_range]; omega
      rw [heq] at hx ⊢
      exact ih x hx
    · have heq : (Finset.range (k + 1)).erase j = insert k ((Finset.range k).erase j) := by
        ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega
      have hk_not : k ∉ (Finset.range k).erase j := by simp
      rw [heq, Finset.sum_insert hk_not] at hx
      by_cases hle : x ≤ ∑ i ∈ (Finset.range k).erase j, fibSeq i
      · obtain ⟨B, hB, rfl⟩ := ih x hle
        exact ⟨B, hB.trans (heq ▸ Finset.subset_insert k _), rfl⟩
      · have hstep : fibSeq k ≤ (∑ i ∈ (Finset.range k).erase j, fibSeq i) + 1 := by
          by_cases hjk : j < k
          · have hjmem : j ∈ Finset.range k := Finset.mem_range.mpr hjk
            have hsum_er := Finset.add_sum_erase (Finset.range k) fibSeq hjmem
            rw [sum_fibSeq_range] at hsum_er
            cases k with
            | zero => omega
            | succ k' =>
              have hfib : fibSeq (k' + 1 + 1) = fibSeq (k' + 1) + fibSeq k' := fibSeq_add_two k'
              have hjle : fibSeq j ≤ fibSeq k' := fibSeq_mono (by omega)
              have hpos := fibSeq_pos (k' + 1 + 1)
              omega
          · have her : (Finset.range k).erase j = Finset.range k :=
              Finset.erase_eq_of_notMem (by simp [hjk])
            rw [her, sum_fibSeq_range]
            have hle' : fibSeq k ≤ fibSeq (k + 1) := fibSeq_mono (Nat.le_succ k)
            have hpos := fibSeq_pos (k + 1)
            omega
        have hx_ge : fibSeq k ≤ x := by omega
        have hx_sub : x - fibSeq k ≤ ∑ i ∈ (Finset.range k).erase j, fibSeq i := by omega
        obtain ⟨B, hB, hBsum⟩ := ih (x - fibSeq k) hx_sub
        have hkB : k ∉ B := fun hk => hk_not (hB hk)
        refine ⟨insert k B, ?_, ?_⟩
        · rw [heq]; exact Finset.insert_subset_insert k hB
        · rw [Finset.sum_insert hkB, ← hBsum]; omega

private lemma fibSeq_delete_one_complete (j : ℕ) :
    IsAddCompleteNatSeq' (Function.updateFinset fibSeq {j} 0) := by
  rw [isAddComplete_iff]
  refine ⟨0, fun x _ => ?_⟩
  have hge : x ≤ ∑ i ∈ (Finset.range (x + j + 2)).erase j, fibSeq i := by
    have hcard : x + j + 1 ≤ ((Finset.range (x + j + 2)).erase j).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]; omega
    calc x ≤ ((Finset.range (x + j + 2)).erase j).card := by omega
      _ = ∑ _i ∈ (Finset.range (x + j + 2)).erase j, 1 := by simp
      _ ≤ ∑ i ∈ (Finset.range (x + j + 2)).erase j, fibSeq i :=
          Finset.sum_le_sum fun i _ => fibSeq_pos i
  obtain ⟨B, hB, rfl⟩ := fibSeq_delete_one_represents j (x + j + 2) x hge
  rw [mem_subseqSums'_updateFinset_iff]
  refine ⟨B, ?_, rfl⟩
  rw [Finset.disjoint_singleton_right]
  intro hj
  exact (Finset.mem_erase.mp (hB hj)).1 rfl

private lemma fibSeq_delete_two_missing {i j : ℕ} (hij : i < j) :
    ∀ t : ℕ, fibSeq (j + 1 + 2 * t) - 1 ∉
      subseqSums' (Function.updateFinset fibSeq {i, j} 0) := by
  intro t
  induction t with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero, mem_subseqSums'_updateFinset_iff]
    rintro ⟨B, hdisj, hsum⟩
    have hiB : i ∉ B := fun h => Finset.disjoint_left.mp hdisj h (by simp)
    have hjB : j ∉ B := fun h => Finset.disjoint_left.mp hdisj h (by simp)
    have hBsub : B ⊆ ((Finset.range (j + 1)).erase i).erase j := by
      intro r hr
      refine Finset.mem_erase.mpr ⟨fun h => hjB (h ▸ hr),
        Finset.mem_erase.mpr ⟨fun h => hiB (h ▸ hr), Finset.mem_range.mpr ?_⟩⟩
      by_contra hge
      push Not at hge
      have hle : fibSeq (j + 1) ≤ fibSeq r := fibSeq_mono hge
      have hsingle : fibSeq r ≤ ∑ u ∈ B, fibSeq u :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr
      have hpos := fibSeq_pos (j + 1)
      omega
    have hle := Finset.sum_le_sum_of_subset (f := fibSeq) hBsub
    have h1 := Finset.add_sum_erase (Finset.range (j + 1)) fibSeq
      (Finset.mem_range.mpr (by omega : i < j + 1))
    have h2 := Finset.add_sum_erase ((Finset.range (j + 1)).erase i) fibSeq
      (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (Nat.lt_succ_self j)⟩)
    rw [sum_fibSeq_range, show j + 1 + 1 = j + 2 from rfl, fibSeq_add_two] at h1
    have hpi := fibSeq_pos i
    have hpj := fibSeq_pos (j + 1)
    omega
  | succ t ih =>
    set s := j + 1 + 2 * t
    have heq_idx : j + 1 + 2 * (t + 1) = s + 2 := by omega
    rw [heq_idx, mem_subseqSums'_updateFinset_iff]
    rintro ⟨B, hdisj, hsum⟩
    have hiB : i ∉ B := fun h => Finset.disjoint_left.mp hdisj h (by simp)
    have hjB : j ∉ B := fun h => Finset.disjoint_left.mp hdisj h (by simp)
    have hB_lt : ∀ r ∈ B, r < s + 2 := by
      intro r hr
      by_contra hge
      push Not at hge
      have hle : fibSeq (s + 2) ≤ fibSeq r := fibSeq_mono hge
      have hsingle : fibSeq r ≤ ∑ u ∈ B, fibSeq u :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr
      have hpos := fibSeq_pos (s + 2)
      omega
    have hs1B : s + 1 ∈ B := by
      by_contra hnot
      have hBsub : B ⊆ ((Finset.range (s + 1)).erase i).erase j := by
        intro r hr
        have hrlt := hB_lt r hr
        have hrne : r ≠ s + 1 := fun h => hnot (h ▸ hr)
        refine Finset.mem_erase.mpr ⟨fun h => hjB (h ▸ hr),
          Finset.mem_erase.mpr ⟨fun h => hiB (h ▸ hr), Finset.mem_range.mpr (by omega)⟩⟩
      have hle := Finset.sum_le_sum_of_subset (f := fibSeq) hBsub
      have h1 := Finset.add_sum_erase (Finset.range (s + 1)) fibSeq
        (Finset.mem_range.mpr (by omega : i < s + 1))
      have h2 := Finset.add_sum_erase ((Finset.range (s + 1)).erase i) fibSeq
        (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega : j < s + 1)⟩)
      rw [sum_fibSeq_range, show s + 1 + 1 = s + 2 from rfl] at h1
      have hpi := fibSeq_pos i
      have hpj := fibSeq_pos j
      have hps := fibSeq_pos (s + 2)
      omega
    apply ih
    rw [mem_subseqSums'_updateFinset_iff]
    refine ⟨B.erase (s + 1), Disjoint.mono_left (Finset.erase_subset _ _) hdisj, ?_⟩
    have her := Finset.add_sum_erase B fibSeq hs1B
    have hfib := fibSeq_add_two s
    have hps := fibSeq_pos s
    omega

private lemma fibSeq_delete_two_incomplete {i j : ℕ} (hij : i < j) :
    ¬ IsAddCompleteNatSeq' (Function.updateFinset fibSeq {i, j} 0) := by
  rw [not_isAddComplete_iff]
  intro N
  refine ⟨fibSeq (j + 1 + 2 * N) - 1, ?_, fibSeq_delete_two_missing hij N⟩
  have hge : ∀ k, k ≤ fibSeq (k + 1) := by
    intro k
    induction k with
    | zero => simp [fibSeq]
    | succ k ih =>
      cases k with
      | zero => decide
      | succ k' =>
        have h1 : fibSeq (k' + 1 + 1 + 1) = fibSeq (k' + 1 + 1) + fibSeq (k' + 1) :=
          fibSeq_add_two (k' + 1)
        have h2 := fibSeq_pos (k' + 1)
        omega
  have := hge (j + 2 * N)
  have hmono := fibSeq_mono (show j + 2 * N + 1 ≤ j + 1 + 2 * N by omega)
  omega

/-! ### Section 3: Unboundedness and extraction of a deletion-minimal positive sequence -/

private lemma monotone_unbounded_of_delete_incomplete {a : ℕ → ℕ} (ha : Monotone a)
    (hcomp : IsAddCompleteNatSeq' a) {n : ℕ}
    (hdel : ∀ t : Finset ℕ, t.card = n → ¬ IsAddCompleteNatSeq' (Function.updateFinset a t 0)) :
    ∀ M : ℕ, ∃ k : ℕ, M < a k := by
  by_contra hbdd
  push Not at hbdd
  obtain ⟨M, hM⟩ := hbdd
  have hmax : ∃ c, (∃ k, a k = c) ∧ ∀ k, a k ≤ c := by
    classical
    set S := (Finset.range (M + 1)).filter (fun v => ∃ k, a k = v)
    have hSne : S.Nonempty := ⟨a 0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hM 0; omega), ⟨0, rfl⟩⟩⟩
    refine ⟨S.max' hSne, ?_, ?_⟩
    · exact (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    · intro k
      exact Finset.le_max' S (a k) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := hM k; omega), ⟨k, rfl⟩⟩)
  obtain ⟨c, ⟨K, hK⟩, hle⟩ := hmax
  have hconst : ∀ k ≥ K, a k = c := fun k hk => le_antisymm (hle k) (hK ▸ ha hk)
  set t : Finset ℕ := (Finset.range n).image (fun r => K + r)
  have htcard : t.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  apply hdel t htcard
  refine hcomp.mono fun x hx => ?_
  rcases hx with ⟨B, rfl⟩
  rw [mem_subseqSums'_updateFinset_iff]
  classical
  set shift := K + n + (if hB : B.Nonempty then B.max' hB + 1 else 1)
  set B1 := B \ t
  set B2 := (B ∩ t).image (fun r => r + shift)
  have hdisj12 : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rcases Finset.mem_image.mp hu2 with ⟨r, _, rfl⟩
    have huB : r + shift ∈ B := (Finset.mem_sdiff.mp hu1).1
    have hBne : B.Nonempty := ⟨r + shift, huB⟩
    have hleB := Finset.le_max' B (r + shift) huB
    have hshift : shift = K + n + (B.max' hBne + 1) := by simp only [shift, hBne, ↓reduceDIte]
    omega
  have hdisj_t : Disjoint (B1 ∪ B2) t := by
    rw [Finset.disjoint_union_left]
    refine ⟨disjoint_sdiff_left, ?_⟩
    rw [Finset.disjoint_left]
    intro u hu2 hut
    rcases Finset.mem_image.mp hu2 with ⟨r, _, rfl⟩
    rcases Finset.mem_image.mp hut with ⟨j, hj, hj_eq⟩
    have := Finset.mem_range.mp hj
    omega
  refine ⟨B1 ∪ B2, hdisj_t, ?_⟩
  rw [Finset.sum_union hdisj12]
  have hB2sum : ∑ u ∈ B2, a u = ∑ r ∈ B ∩ t, a r := by
    rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrt : r ∈ t := (Finset.mem_inter.mp hr).2
    rcases Finset.mem_image.mp hrt with ⟨j, _, rfl⟩
    rw [hconst (K + j + shift) (by omega), hconst (K + j) (by omega)]
  have hsplitB : B = B1 ∪ (B ∩ t) := by
    ext r; simp only [B1, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hdisj_bi : Disjoint B1 (B ∩ t) :=
    Disjoint.mono_right Finset.inter_subset_right disjoint_sdiff_left
  rw [hB2sum, ← Finset.sum_union hdisj_bi, ← hsplitB]

/-- Strict-mono enumeration of the complement of a finite set `E : Finset ℕ`. -/
private noncomputable def enumCompl (E : Finset ℕ) : ℕ → ℕ
  | 0 => Nat.find (Infinite.exists_notMem_finset E)
  | r + 1 =>
    Nat.find (show ∃ k, enumCompl E r < k ∧ k ∉ E by
      obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (E ∪ Finset.range (enumCompl E r + 1))
      refine ⟨k, ?_, fun h => hk (Finset.mem_union_left _ h)⟩
      by_contra hle; push Not at hle
      exact hk (Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))))

private lemma enumCompl_notMem (E : Finset ℕ) (r : ℕ) : enumCompl E r ∉ E := by
  cases r with
  | zero => exact Nat.find_spec (Infinite.exists_notMem_finset E)
  | succ r => exact (Nat.find_spec (show ∃ k, enumCompl E r < k ∧ k ∉ E by
      obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (E ∪ Finset.range (enumCompl E r + 1))
      exact ⟨k, by by_contra hle; push Not at hle; exact hk (Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))),
        fun h => hk (Finset.mem_union_left _ h)⟩)).2

private lemma enumCompl_strictMono (E : Finset ℕ) : StrictMono (enumCompl E) := by
  refine strictMono_nat_of_lt_succ fun r => ?_
  exact (Nat.find_spec (show ∃ k, enumCompl E r < k ∧ k ∉ E by
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (E ∪ Finset.range (enumCompl E r + 1))
    exact ⟨k, by by_contra hle; push Not at hle; exact hk (Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))),
      fun h => hk (Finset.mem_union_left _ h)⟩)).1

private lemma enumCompl_surj (E : Finset ℕ) {n : ℕ} (hn : n ∉ E) :
    ∃ r : ℕ, enumCompl E r = n := by
  by_contra hnot
  push Not at hnot
  have hgt : ∀ r, enumCompl E r < n := by
    intro r
    induction r with
    | zero =>
      have hle : enumCompl E 0 ≤ n := Nat.find_min' (Infinite.exists_notMem_finset E) hn
      exact lt_of_le_of_ne hle (hnot 0)
    | succ r ih =>
      have hle : enumCompl E (r + 1) ≤ n := Nat.find_min' _ ⟨ih, hn⟩
      exact lt_of_le_of_ne hle (hnot (r + 1))
  have h1 : n ≤ enumCompl E n := (enumCompl_strictMono E).id_le n
  have h2 := hgt n
  omega

private lemma range_enumCompl_subset (E : Finset ℕ) (k : ℕ) :
    Finset.range (enumCompl E k) ⊆ (Finset.range k).image (enumCompl E) ∪ E := by
  intro n hn
  rw [Finset.mem_range] at hn
  by_cases hnE : n ∈ E
  · exact Finset.mem_union_right _ hnE
  · obtain ⟨r, rfl⟩ := enumCompl_surj E hnE
    have hrk : r < k := (enumCompl_strictMono E).lt_iff_lt.mp hn
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hrk, rfl⟩)

/-! ### Section 4: Lemma 3 (Diverging prefix slack) -/

private lemma diverging_slack_of_delete_one_complete {a : ℕ → ℕ} (ha : Monotone a)
    (hunb : ∀ M, ∃ k, M < a k)
    (h1 : ∀ i : ℕ, IsAddCompleteNatSeq' (Function.updateFinset a {i} 0)) :
    ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, a k + M ≤ ∑ r ∈ Finset.range k, a r := by
  intro M
  obtain ⟨i, hi⟩ := hunb (M + 1)
  obtain ⟨T, hT⟩ := (isAddComplete_iff _).mp (h1 i)
  obtain ⟨K0, hK0⟩ := hunb T
  refine ⟨max (i + 1) K0, fun k hk => ?_⟩
  have hki : i < k := by omega
  have hak : T < a k := lt_of_lt_of_le hK0 (ha (by omega))
  have hmem := hT (a k - 1) (by omega)
  rw [mem_subseqSums'_updateFinset_iff] at hmem
  obtain ⟨B, hdisj, hBsum⟩ := hmem
  have hiB : i ∉ B := by simpa [Finset.disjoint_singleton_right] using hdisj
  have hBsub : B ⊆ (Finset.range k).erase i := by
    intro r hr
    refine Finset.mem_erase.mpr ⟨fun h => hiB (h ▸ hr), Finset.mem_range.mpr ?_⟩
    by_contra hge
    push Not at hge
    have hle := ha hge
    have hsingle := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hr
    omega
  have hle := Finset.sum_le_sum_of_subset (f := a) hBsub
  have her := Finset.add_sum_erase (Finset.range k) a (Finset.mem_range.mpr hki)
  omega

/-! ### Section 5: Theorem 2 (Central-Interval Theorem from diverging slack) -/

section CentralInterval

variable (b : ℕ → ℕ)

private def pSum (k : ℕ) : ℕ := ∑ r ∈ Finset.range k, b r

private def pSet (k : ℕ) : Set ℕ :=
  { x | ∃ B ⊆ Finset.range k, x = ∑ r ∈ B, b r }

private lemma pSum_zero : pSum b 0 = 0 := by simp [pSum]

private lemma pSum_succ (k : ℕ) : pSum b (k + 1) = pSum b k + b k := by
  simp [pSum, Finset.sum_range_succ]

private lemma pSum_mono {j k : ℕ} (h : j ≤ k) : pSum b j ≤ pSum b k :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma pSum_strictMono (hbpos : ∀ r, 1 ≤ b r) {j k : ℕ} (h : j < k) :
    pSum b j < pSum b k := by
  have hle : pSum b (j + 1) ≤ pSum b k := pSum_mono b h
  rw [pSum_succ] at hle
  have := hbpos j
  omega

private lemma pSet_mono {j k : ℕ} (h : j ≤ k) : pSet b j ⊆ pSet b k := by
  rintro x ⟨B, hB, rfl⟩
  exact ⟨B, hB.trans (Finset.range_mono h), rfl⟩

private lemma zero_mem_pSet (k : ℕ) : 0 ∈ pSet b k :=
  ⟨∅, Finset.empty_subset _, by simp⟩

private lemma pSet_complement {k x : ℕ} (hx : x ∈ pSet b k) : pSum b k - x ∈ pSet b k := by
  classical
  rcases hx with ⟨B, hB, rfl⟩
  refine ⟨Finset.range k \ B, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff hB (f := b)
  change (∑ r ∈ Finset.range k \ B, b r) + (∑ r ∈ B, b r) = pSum b k at hadd
  omega

private lemma pSet_add_term {j k x : ℕ} (hjk : j < k) (hx : x ∈ pSet b j) :
    x + b j ∈ pSet b k := by
  rcases hx with ⟨B, hB, rfl⟩
  have hjB : j ∉ B := fun h => by have := Finset.mem_range.mp (hB h); omega
  refine ⟨insert j B, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrB
    · exact Finset.mem_range.mpr hjk
    · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp (hB hrB)) hjk)
  · rw [Finset.sum_insert hjB, add_comm]

private lemma pSet_add_any_term {j r k x : ℕ} (hjr : j ≤ r) (hrk : r < k) (hx : x ∈ pSet b j) :
    x + b r ∈ pSet b k := by
  rcases hx with ⟨B, hB, rfl⟩
  have hrB : r ∉ B := fun h => by have := Finset.mem_range.mp (hB h); omega
  refine ⟨insert r B, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huB
    · exact Finset.mem_range.mpr hrk
    · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (hB huB))
        (le_trans hjr (Nat.le_of_lt hrk)))
  · rw [Finset.sum_insert hrB, add_comm]

private lemma pSum_diff_eq_const {l j c : ℕ} (hlj : l ≤ j)
    (hconst : ∀ r, l ≤ r → r < j → b r = c) :
    pSum b j = pSum b l + (j - l) * c := by
  classical
  have hsub : Finset.range l ⊆ Finset.range j := Finset.range_mono hlj
  have hadd := Finset.sum_sdiff hsub (f := b)
  change (∑ r ∈ Finset.range j \ Finset.range l, b r) + pSum b l = pSum b j at hadd
  have hsum : ∑ r ∈ Finset.range j \ Finset.range l, b r = (j - l) * c := by
    calc ∑ r ∈ Finset.range j \ Finset.range l, b r
        = ∑ _r ∈ Finset.range j \ Finset.range l, c :=
          Finset.sum_congr rfl fun r hr => by
            rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hr
            exact hconst r (by omega) hr.1
      _ = (Finset.range j \ Finset.range l).card * c := by simp
      _ = (j - l) * c := by
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, Finset.card_range]
  omega

private lemma mem_pSet_of_lt_term {b : ℕ → ℕ} (hbmono : Monotone b)
    {k x : ℕ} (hx : x ∈ subseqSums' b) (hlt : x < b k) : x ∈ pSet b k := by
  rcases hx with ⟨B, rfl⟩
  refine ⟨B, fun r hr => Finset.mem_range.mpr ?_, rfl⟩
  by_contra hge
  push Not at hge
  have h1 := hbmono hge
  have h2 := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) hr
  omega

/-- Lemma 6: Any `x ≤ S_N` missing from `P_N` lies just below some cut total `S_j`, with `S_j - x ∉ FS(b)`. -/
private lemma lemma6_cut {b : ℕ → ℕ} (hbmono : Monotone b)
    {N x : ℕ} (hxle : x ≤ pSum b N) (hxnot : x ∉ pSet b N) :
    ∃ j ≤ N, ∃ u, u ∉ subseqSums' b ∧ x + u = pSum b j := by
  classical
  have hex : ∃ j, x ≤ pSum b j := ⟨N, hxle⟩
  set j := Nat.find hex
  have hjle : j ≤ N := Nat.find_min' hex hxle
  have hxj : x ≤ pSum b j := Nat.find_spec hex
  have hjpos : 1 ≤ j := by
    by_contra hj0
    have hj_eq : j = 0 := by omega
    rw [hj_eq, pSum_zero] at hxj
    have hx0 : x = 0 := by omega
    exact hxnot (hx0 ▸ zero_mem_pSet b N)
  have hprev : pSum b (j - 1) < x := by
    by_contra hge
    push Not at hge
    exact Nat.find_min hex (show j - 1 < j by omega) hge
  set u := pSum b j - x
  have hu_lt : u < b (j - 1) := by
    have hstep : pSum b j = pSum b (j - 1) + b (j - 1) := by
      have := pSum_succ b (j - 1)
      rwa [show j - 1 + 1 = j by omega] at this
    omega
  refine ⟨j, hjle, u, ?_, by omega⟩
  intro humem
  have hu_p : u ∈ pSet b (j - 1) := mem_pSet_of_lt_term hbmono humem hu_lt
  have hu_pj : u ∈ pSet b j := pSet_mono b (by omega) hu_p
  have hx_pj : pSum b j - u ∈ pSet b j := pSet_complement b hu_pj
  have hx_eq : pSum b j - u = x := by omega
  rw [hx_eq] at hx_pj
  exact hxnot (pSet_mono b hjle hx_pj)

/-- Lemma 7: If `S_j - e ∉ P_k` (`j < k`, `e ∉ FS(b)`, `b_j ≥ T`), then the first strictly larger
term `b_m > b_j` satisfies `b_m - b_j ≤ e`. -/
private lemma lemma7_jump {b : ℕ → ℕ} (hbmono : Monotone b)
    {T : ℕ} (hT : ∀ x ≥ T, x ∈ subseqSums' b)
    {j k m e : ℕ} (hjk : j < k) (hjm : j < m)
    (he_not : e ∉ subseqSums' b) (he_lt : e < T)
    (hbj_ge : T ≤ b j)
    (hconst : ∀ r, j ≤ r → r < m → b r = b j)
    (hmiss : pSum b j - e ∉ pSet b k) :
    b m - b j ≤ e := by
  by_contra hgt
  push Not at hgt
  have hbm_ge : b j ≤ b m := hbmono (Nat.le_of_lt hjm)
  set w := b j + e
  have hw_lt : w < b m := by omega
  have hw_mem : w ∈ subseqSums' b := hT w (by omega)
  have hw_pm : w ∈ pSet b m := mem_pSet_of_lt_term hbmono hw_mem hw_lt
  rcases hw_pm with ⟨A, hA, hwA⟩
  classical
  set A_hi := A.filter (fun r => j ≤ r)
  set A_lo := A.filter (fun r => r < j)
  have hAsplit : A = A_lo ∪ A_hi := by
    ext r; simp only [A_lo, A_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hr
      rcases lt_or_ge r j with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr ⟨hr, h⟩
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
  have hdisj : Disjoint A_lo A_hi := by
    rw [Finset.disjoint_left]; intro r h1 h2
    simp only [A_lo, A_hi, Finset.mem_filter] at h1 h2; omega
  have hsum_hi : ∑ r ∈ A_hi, b r = A_hi.card * b j := by
    calc ∑ r ∈ A_hi, b r
        = ∑ _r ∈ A_hi, b j := Finset.sum_congr rfl fun r hr => by
            have hrA := (Finset.mem_filter.mp hr).1
            have hrj := (Finset.mem_filter.mp hr).2
            exact hconst r hrj (Finset.mem_range.mp (hA hrA))
      _ = A_hi.card * b j := by simp
  have hw_split : w = (∑ r ∈ A_lo, b r) + A_hi.card * b j := by
    rw [hwA, hAsplit, Finset.sum_union hdisj, hsum_hi]
  have hcard0 : A_hi.card = 0 := by
    rcases Nat.lt_trichotomy A_hi.card 1 with h0 | h1 | h2
    · omega
    · exfalso
      apply he_not
      refine ⟨A_lo, ?_⟩
      rw [h1, one_mul] at hw_split
      omega
    · exfalso
      have : 2 * b j ≤ A_hi.card * b j := Nat.mul_le_mul_right (b j) h2
      omega
  have hAhi_empty : A_hi = ∅ := Finset.card_eq_zero.mp hcard0
  have hA_sub_j : A ⊆ Finset.range j := by
    intro r hr
    have hnot : r ∉ A_hi := by simp [hAhi_empty]
    simp only [A_hi, Finset.mem_filter, not_and, not_le] at hnot
    exact Finset.mem_range.mpr (hnot hr)
  have hw_pj : w ∈ pSet b j := ⟨A, hA_sub_j, hwA⟩
  have hcomp_pj : pSum b j - w ∈ pSet b j := pSet_complement b hw_pj
  have hadd_pk : (pSum b j - w) + b j ∈ pSet b k := pSet_add_term b hjk hcomp_pj
  have hw_le_S : w ≤ pSum b j := by
    rw [hwA]
    exact Finset.sum_le_sum_of_subset hA_sub_j
  have heq : (pSum b j - w) + b j = pSum b j - e := by
    simp only [w] at hw_le_S ⊢; omega
  rw [heq] at hadd_pk
  exact hmiss hadd_pk

/-- Lemma 8: A nonempty tight cluster of integers missing from `P_j` (far enough out) all share a
single cut index `l < j`. -/
private lemma lemma8_cluster {b : ℕ → ℕ} (hbmono : Monotone b)
    {H : Finset ℕ} {h T : ℕ}
    (hT_comp : ∀ u ≥ T, u ∈ subseqSums' b)
    (hH_iff : ∀ u, u ∈ H ↔ u < T ∧ u ∉ subseqSums' b)
    (hH_le : ∀ u ∈ H, 1 ≤ u ∧ u ≤ h)
    {j M₀ : ℕ}
    (hM₀ : ∀ l, M₀ ≤ pSum b l → 3 * h < b l)
    {R : Finset ℕ} (hRne : R.Nonempty)
    (hR_miss : ∀ x ∈ R, x + T ≤ pSum b j ∧ x ∉ pSet b j)
    (hR_min : M₀ ≤ R.min' hRne)
    (hR_spread : R.max' hRne - R.min' hRne ≤ 2 * h) :
    ∃ l < j, ∃ E' : Finset ℕ, E'.Nonempty ∧ E' ⊆ H ∧
      R.min' hRne < pSum b l ∧
      R = E'.image (fun e => pSum b l - e) ∧
      ∀ e ∈ E', e ≤ pSum b l := by
  classical
  have hcut : ∀ x ∈ R, ∃ l < j, ∃ e ∈ H, x + e = pSum b l := by
    intro x hx
    obtain ⟨hxle, hxnot⟩ := hR_miss x hx
    obtain ⟨l, hlj, u, hunot, hxu⟩ := lemma6_cut hbmono (by omega) hxnot
    have hu_lt : u < T := by
      by_contra hge; push Not at hge
      exact hunot (hT_comp u hge)
    have hl_lt : l < j := by
      by_contra hge; push Not at hge
      have heq : l = j := le_antisymm hlj hge
      rw [heq] at hxu
      omega
    exact ⟨l, hl_lt, u, (hH_iff u).mpr ⟨hu_lt, hunot⟩, hxu⟩
  have ⟨x₀, hx₀⟩ := hRne
  obtain ⟨l, hlj, e₀, he₀H, hx₀_eq⟩ := hcut x₀ hx₀
  have hsame : ∀ x ∈ R, ∃ e ∈ H, x + e = pSum b l := by
    intro x hx
    obtain ⟨lx, _, ex, hexH, hx_eq⟩ := hcut x hx
    have hlx_eq : lx = l := by
      rcases lt_trichotomy lx l with hlt | heq | hgt
      · exfalso
        have hstep : pSum b lx + b lx ≤ pSum b l := by
          rw [← pSum_succ]; exact pSum_mono b hlt
        have hx_ge : M₀ ≤ x := le_trans hR_min (Finset.min'_le R x hx)
        have hblx : 3 * h < b lx := hM₀ lx (by omega)
        have hx0_le : x₀ ≤ R.max' hRne := Finset.le_max' R x₀ hx₀
        have hx_ge_min : R.min' hRne ≤ x := Finset.min'_le R x hx
        have he0_le := (hH_le e₀ he₀H).2
        have hex_ge := (hH_le ex hexH).1
        omega
      · exact heq
      · exfalso
        have hstep : pSum b l + b l ≤ pSum b lx := by
          rw [← pSum_succ]; exact pSum_mono b hgt
        have hx0_ge : M₀ ≤ x₀ := le_trans hR_min (Finset.min'_le R x₀ hx₀)
        have hbl : 3 * h < b l := hM₀ l (by omega)
        have hx_le : x ≤ R.max' hRne := Finset.le_max' R x hx
        have hx0_ge_min : R.min' hRne ≤ x₀ := Finset.min'_le R x₀ hx₀
        have hex_le := (hH_le ex hexH).2
        have he0_ge := (hH_le e₀ he₀H).1
        omega
    exact ⟨ex, hexH, hlx_eq ▸ hx_eq⟩
  set E' := R.image (fun x => pSum b l - x)
  refine ⟨l, hlj, E', hRne.image _, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨x, hxR, rfl⟩
    obtain ⟨ex, hexH, hxeq⟩ := hsame x hxR
    have : pSum b l - x = ex := by omega
    rwa [this]
  · obtain ⟨em, hemH, hmeq⟩ := hsame (R.min' hRne) (Finset.min'_mem R hRne)
    have := (hH_le em hemH).1
    omega
  · ext x
    simp only [E', Finset.mem_image]
    constructor
    · intro hxR
      obtain ⟨ex, _, hxeq⟩ := hsame x hxR
      exact ⟨pSum b l - x, ⟨x, hxR, rfl⟩, by omega⟩
    · rintro ⟨e, ⟨y, hyR, rfl⟩, rfl⟩
      obtain ⟨ey, _, hyeq⟩ := hsame y hyR
      have : pSum b l - (pSum b l - y) = y := by omega
      rwa [this]
  · intro e he
    rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
    exact Nat.sub_le _ _

private def isState (b : ℕ → ℕ) (H : Finset ℕ) (j k : ℕ) (E : Finset ℕ) : Prop :=
  j < k ∧ E.Nonempty ∧ E ⊆ H ∧ ∀ e ∈ E, pSum b j - e ∉ pSet b k

private def isDistinct (b : ℕ → ℕ) (j k : ℕ) : Prop := b j < b (k - 1)

private noncomputable def phi (b : ℕ → ℕ) (h : ℕ) (j k : ℕ) (E : Finset ℕ) : ℕ := by
  classical
  exact if isDistinct b j k then (h + 1) * (E.card + 1)
    else (h + 1) * E.card + if hE : E.Nonempty then E.min' hE else 0

private lemma phi_le {b : ℕ → ℕ} {H : Finset ℕ} {h : ℕ}
    (hH_le : ∀ u ∈ H, 1 ≤ u ∧ u ≤ h) {j k : ℕ} {E : Finset ℕ}
    (hst : isState b H j k E) :
    phi b h j k E ≤ (h + 1) * (H.card + 1) := by
  classical
  obtain ⟨_, hEne, hEH, _⟩ := hst
  have hcard : E.card ≤ H.card := Finset.card_le_card hEH
  simp only [phi, hEne, ↓reduceDIte]
  split_ifs with hdist
  · exact Nat.mul_le_mul_left (h + 1) (Nat.succ_le_succ hcard)
  · have hmin : E.min' hEne ≤ h := (hH_le _ (hEH (Finset.min'_mem E hEne))).2
    have h1 : (h + 1) * E.card ≤ (h + 1) * H.card := Nat.mul_le_mul_left (h + 1) hcard
    have h2 : (h + 1) * (H.card + 1) = (h + 1) * H.card + (h + 1) := by ring
    omega

/-- Transition lemma: any sufficiently late state `(j, k, E)` transitions to a late state
`(l, j', E')` with strictly larger potential `phi`. -/
private lemma state_transition {b : ℕ → ℕ} (hbmono : Monotone b)
    (hbpos : ∀ r, 1 ≤ b r) (hbunb : ∀ M, ∃ k, M < b k)
    (hslack : ∀ M, ∃ K, ∀ k ≥ K, b k + M ≤ pSum b k)
    {H : Finset ℕ} {h T : ℕ}
    (hT : T = h + 1) (hh_pos : 1 ≤ h)
    (hT_comp : ∀ u ≥ T, u ∈ subseqSums' b)
    (hH_iff : ∀ u, u ∈ H ↔ u < T ∧ u ∉ subseqSums' b)
    (hH_le : ∀ u ∈ H, 1 ≤ u ∧ u ≤ h)
    (L : ℕ) :
    ∃ J : ℕ, ∀ j k E, J ≤ j → isState b H j k E →
      ∃ l j' E', L ≤ l ∧ isState b H l j' E' ∧ phi b h j k E < phi b h l j' E' := by
  classical
  obtain ⟨K_big, hK_big⟩ := hbunb (3 * h)
  set L₁ := max (max L 1) K_big
  have hL₁_b : ∀ l ≥ L₁, 3 * h < b l := fun l hl =>
    lt_of_lt_of_le hK_big (hbmono (by omega))
  set M₀ := pSum b L₁
  have hM₀_ge : ∀ l, M₀ ≤ pSum b l → L₁ ≤ l := by
    intro l hl
    by_contra hlt; push Not at hlt
    have := pSum_strictMono b hbpos hlt
    omega
  have hM₀_b : ∀ l, M₀ ≤ pSum b l → 3 * h < b l := fun l hl => hL₁_b l (hM₀_ge l hl)
  obtain ⟨K_sl, hK_sl⟩ := hslack (M₀ + 2 * h)
  obtain ⟨K_gt0, hK_gt0⟩ := hbunb (b 0)
  set J₁ := max (max L₁ K_sl) K_gt0
  obtain ⟨J₂, hJ₂⟩ := hbunb (b J₁)
  set J := max J₁ J₂
  refine ⟨J, fun j k E hjJ hst => ?_⟩
  obtain ⟨hjk, hEne, hEH, hEmiss⟩ := hst
  have hj_J₁ : J₁ ≤ j := by omega
  have hbj_3h : 3 * h < b j := hL₁_b j (by omega)
  have hbj_T : T ≤ b j := by omega
  have hsl_j : b j + (M₀ + 2 * h) ≤ pSum b j := hK_sl j (by omega)
  by_cases hdist : isDistinct b j k
  · -- Case 1: distinct state (`b j < b (k - 1)`)
    have hj_lt_km1 : j < k - 1 := by
      by_contra hge
      have heq : j = k - 1 := by omega
      simp only [isDistinct, heq] at hdist
      exact lt_irrefl _ hdist
    have hex_m : ∃ r, j < r ∧ b j < b r := ⟨k - 1, hj_lt_km1, hdist⟩
    set m := Nat.find hex_m
    have hjm : j < m := (Nat.find_spec hex_m).1
    have hbm_gt : b j < b m := (Nat.find_spec hex_m).2
    have hmk : m < k := by
      have hle : m ≤ k - 1 := Nat.find_min' hex_m ⟨hj_lt_km1, hdist⟩
      omega
    have hconst_jm : ∀ r, j ≤ r → r < m → b r = b j := by
      intro r hrj hrm
      rcases eq_or_lt_of_le hrj with rfl | hlt
      · rfl
      · have hnot : ¬ (j < r ∧ b j < b r) := Nat.find_min hex_m hrm
        have hle : b r ≤ b j := by
          by_contra hgt; push Not at hgt; exact hnot ⟨hlt, hgt⟩
        exact le_antisymm hle (hbmono hrj)
    set a := b j
    set b' := b m
    -- Apply Lemma 7 to `E.min' hEne`
    have heminH : E.min' hEne ∈ H := hEH (Finset.min'_mem E hEne)
    have hjump : b' - a ≤ E.min' hEne := lemma7_jump hbmono hT_comp hjk hjm
      ((hH_iff _).mp heminH).2 ((hH_iff _).mp heminH).1 hbj_T hconst_jm
      (hEmiss _ (Finset.min'_mem E hEne))
    have hjump_h : b' - a ≤ h := le_trans hjump (hH_le _ heminH).2
    set R₁ := E.image (fun e => pSum b j - a - e)
    set R₂ := E.image (fun e => pSum b j - b' - e)
    set R := R₁ ∪ R₂
    have hRne : R.Nonempty := (hEne.image _).mono Finset.subset_union_left
    have hR_bounds : ∀ x ∈ R, M₀ ≤ x ∧ x + T ≤ pSum b j ∧
        pSum b j - b' - h ≤ x ∧ x ≤ pSum b j - a - 1 := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨e, heE, rfl⟩
        have ⟨he1, heh⟩ := hH_le e (hEH heE)
        omega
      · rcases Finset.mem_image.mp hx2 with ⟨e, heE, rfl⟩
        have ⟨he1, heh⟩ := hH_le e (hEH heE)
        omega
    have hR_miss : ∀ x ∈ R, x + T ≤ pSum b j ∧ x ∉ pSet b j := by
      intro x hx
      refine ⟨(hR_bounds x hx).2.1, fun hxp => ?_⟩
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨e, heE, rfl⟩
        have ⟨_, heh⟩ := hH_le e (hEH heE)
        have hadd := pSet_add_term b hjk hxp
        have heq : (pSum b j - a - e) + a = pSum b j - e := by omega
        rw [heq] at hadd
        exact hEmiss e heE hadd
      · rcases Finset.mem_image.mp hx2 with ⟨e, heE, rfl⟩
        have ⟨_, heh⟩ := hH_le e (hEH heE)
        have hadd := pSet_add_any_term b (Nat.le_of_lt hjm) hmk hxp
        have heq : (pSum b j - b' - e) + b' = pSum b j - e := by omega
        rw [heq] at hadd
        exact hEmiss e heE hadd
    have hR_min : M₀ ≤ R.min' hRne := (hR_bounds _ (Finset.min'_mem R hRne)).1
    have hR_spread : R.max' hRne - R.min' hRne ≤ 2 * h := by
      have h1 := (hR_bounds _ (Finset.min'_mem R hRne)).2.2.1
      have h2 := (hR_bounds _ (Finset.max'_mem R hRne)).2.2.2
      omega
    obtain ⟨l, hlj, E', hE'ne, hE'H, hmin_lt, hR_eq, hE'_le⟩ :=
      lemma8_cluster hbmono hT_comp hH_iff hH_le hM₀_b hRne hR_miss hR_min hR_spread
    have hl_L₁ : L₁ ≤ l := hM₀_ge l (by omega)
    have hst' : isState b H l j E' := by
      refine ⟨hlj, hE'ne, hE'H, fun e heE' => ?_⟩
      have hmemR : pSum b l - e ∈ R := by
        rw [hR_eq]; exact Finset.mem_image.mpr ⟨e, heE', rfl⟩
      exact (hR_miss _ hmemR).2
    -- Show `E.card + 1 ≤ E'.card`
    have hR₁_card : R₁.card = E.card := by
      refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
      have ⟨_, h1h⟩ := hH_le e₁ (hEH he₁)
      have ⟨_, h2h⟩ := hH_le e₂ (hEH he₂)
      omega
    set x_extra := pSum b j - b' - E.max' hEne
    have hx_extra_R : x_extra ∈ R :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨E.max' hEne, Finset.max'_mem E hEne, rfl⟩)
    have hx_extra_not_R₁ : x_extra ∉ R₁ := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨e, heE, heq⟩
      have he_le : e ≤ E.max' hEne := Finset.le_max' E e heE
      have ⟨_, heh⟩ := hH_le e (hEH heE)
      have ⟨_, hmaxh⟩ := hH_le (E.max' hEne) (hEH (Finset.max'_mem E hEne))
      omega
    have hcard_lt : E.card + 1 ≤ R.card := by
      have hsub : insert x_extra R₁ ⊆ R := Finset.insert_subset hx_extra_R Finset.subset_union_left
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hx_extra_not_R₁, hR₁_card] at hle
      exact hle
    have hE'_card : R.card = E'.card := by
      rw [hR_eq]
      refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
      have h1 := hE'_le e₁ he₁
      have h2 := hE'_le e₂ he₂
      omega
    refine ⟨l, j, E', by omega, hst', ?_⟩
    simp only [phi, hdist, ite_true, hE'ne, ↓reduceDIte]
    split_ifs with hdist'
    · have : E.card + 1 < E'.card + 1 := by omega
      exact Nat.mul_lt_mul_of_pos_left this (by omega)
    · have hmin1 : 1 ≤ E'.min' hE'ne := (hH_le _ (hE'H (Finset.min'_mem E' hE'ne))).1
      have hmul : (h + 1) * (E.card + 1) ≤ (h + 1) * E'.card :=
        Nat.mul_le_mul_left (h + 1) (by omega)
      omega
  · -- Case 2: constant state (`b j = b (k - 1)`)
    set a := b j
    have hconst_jk : ∀ r, j ≤ r → r < k → b r = a := by
      intro r hrj hrk
      have hle1 : a ≤ b r := hbmono hrj
      have hle2 : b r ≤ b (k - 1) := hbmono (by omega)
      have hle3 : b (k - 1) ≤ a := by
        simp only [isDistinct] at hdist; omega
      omega
    -- Collapse constant run to the first index `j₀` with `b j₀ = a`
    have hex_j₀ : ∃ r, b r = a := ⟨j, rfl⟩
    set j₀ := Nat.find hex_j₀
    have hj₀_le : j₀ ≤ j := Nat.find_min' hex_j₀ rfl
    have hbj₀ : b j₀ = a := Nat.find_spec hex_j₀
    have hj₀_gt_J₁ : J₁ < j₀ := by
      by_contra hle; push Not at hle
      have h1 : b j₀ ≤ b J₁ := hbmono hle
      have h2 : b J ≤ b j := hbmono hjJ
      have h3 : b J₁ < b J := lt_of_lt_of_le hJ₂ (hbmono (by omega))
      omega
    have hj₀_pos : 1 ≤ j₀ := by omega
    have hbj₀_prev : b (j₀ - 1) < a := by
      have hle : b (j₀ - 1) ≤ a := hbj₀ ▸ hbmono (by omega)
      have hne : b (j₀ - 1) ≠ a := Nat.find_min hex_j₀ (show j₀ - 1 < j₀ by omega)
      omega
    have hconst_j₀j : ∀ r, j₀ ≤ r → r < j + 1 → b r = a := by
      intro r hr1 hr2
      have h1 : a ≤ b r := hbj₀ ▸ hbmono hr1
      have h2 : b r ≤ a := hbmono (by omega)
      omega
    have hsl_j₀ : a + (M₀ + 2 * h) ≤ pSum b j₀ := by
      rw [← hbj₀]; exact hK_sl j₀ (by omega)
    have hmiss_j₀ : ∀ e ∈ E, pSum b j₀ - a - e ∉ pSet b j₀ := by
      intro e heE ⟨A, hA, hAsum⟩
      have ⟨_, heh⟩ := hH_le e (hEH heE)
      set U := Finset.range (j + 1) \ Finset.range j₀
      have hdisj_AU : Disjoint A U := by
        rw [Finset.disjoint_left]
        intro r hrA hrU
        exact (Finset.mem_sdiff.mp hrU).2 (hA hrA)
      have hAU_sub : A ∪ U ⊆ Finset.range k := by
        intro r hr
        rcases Finset.mem_union.mp hr with hrA | hrU
        · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (hA hrA); omega)
        · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_sdiff.mp hrU).1; omega)
      have hUsum : ∑ r ∈ U, b r = (j + 1 - j₀) * a := by
        have hsub : Finset.range j₀ ⊆ Finset.range (j + 1) := Finset.range_mono (by omega)
        calc ∑ r ∈ U, b r
            = ∑ _r ∈ U, a := Finset.sum_congr rfl fun r hr => by
                rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hr
                exact hconst_j₀j r (by omega) hr.1
          _ = U.card * a := by simp
          _ = (j + 1 - j₀) * a := by
              rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, Finset.card_range]
      have hSdiff : pSum b (j + 1) = pSum b j₀ + (j + 1 - j₀) * a :=
        pSum_diff_eq_const b (by omega) hconst_j₀j
      have hSsucc : pSum b (j + 1) = pSum b j + a := pSum_succ b j
      have hsum_AU : ∑ r ∈ A ∪ U, b r = pSum b j - e := by
        rw [Finset.sum_union hdisj_AU, ← hAsum, hUsum]
        omega
      exact hEmiss e heE ⟨A ∪ U, hAU_sub, hsum_AU.symm⟩
    set R := E.image (fun e => pSum b j₀ - a - e)
    have hRne : R.Nonempty := hEne.image _
    have hR_bounds : ∀ x ∈ R, M₀ ≤ x ∧ x + T ≤ pSum b j₀ ∧
        pSum b j₀ - a - h ≤ x ∧ x ≤ pSum b j₀ - a - 1 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, heE, rfl⟩
      have ⟨he1, heh⟩ := hH_le e (hEH heE)
      omega
    have hR_miss : ∀ x ∈ R, x + T ≤ pSum b j₀ ∧ x ∉ pSet b j₀ := by
      intro x hx
      refine ⟨(hR_bounds x hx).2.1, ?_⟩
      rcases Finset.mem_image.mp hx with ⟨e, heE, rfl⟩
      exact hmiss_j₀ e heE
    have hR_min : M₀ ≤ R.min' hRne := (hR_bounds _ (Finset.min'_mem R hRne)).1
    have hR_spread : R.max' hRne - R.min' hRne ≤ 2 * h := by
      have h1 := (hR_bounds _ (Finset.min'_mem R hRne)).2.2.1
      have h2 := (hR_bounds _ (Finset.max'_mem R hRne)).2.2.2
      omega
    obtain ⟨l, hlj₀, E', hE'ne, hE'H, hmin_lt, hR_eq, hE'_le⟩ :=
      lemma8_cluster hbmono hT_comp hH_iff hH_le hM₀_b hRne hR_miss hR_min hR_spread
    have hl_L₁ : L₁ ≤ l := hM₀_ge l (by omega)
    have hst' : isState b H l j₀ E' := by
      refine ⟨hlj₀, hE'ne, hE'H, fun e heE' => ?_⟩
      have hmemR : pSum b l - e ∈ R := by
        rw [hR_eq]; exact Finset.mem_image.mpr ⟨e, heE', rfl⟩
      exact (hR_miss _ hmemR).2
    have hR_card : R.card = E.card := by
      refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
      have ⟨_, h1h⟩ := hH_le e₁ (hEH he₁)
      have ⟨_, h2h⟩ := hH_le e₂ (hEH he₂)
      omega
    have hE'_card : E'.card = E.card := by
      rw [← hR_card, hR_eq]
      symm
      refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
      have h1 := hE'_le e₁ he₁
      have h2 := hE'_le e₂ he₂
      omega
    refine ⟨l, j₀, E', by omega, hst', ?_⟩
    simp only [phi, hdist, ite_false, hEne, ↓reduceDIte]
    split_ifs with hdist'
    · -- Subcase 2a: new state is distinct
      rw [hE'_card]
      have hmin_le : E.min' hEne ≤ h := (hH_le _ (hEH (Finset.min'_mem E hEne))).2
      have hmul : (h + 1) * (E.card + 1) = (h + 1) * E.card + (h + 1) := by ring
      omega
    · -- Subcase 2b: new state is constant
      rw [hE'_card]
      set bv := b l
      have hconst_lj₀ : ∀ r, l ≤ r → r < j₀ → b r = bv := by
        intro r hrl hrj₀
        have h1 : bv ≤ b r := hbmono hrl
        have h2 : b r ≤ b (j₀ - 1) := hbmono (by omega)
        have h3 : b (j₀ - 1) ≤ bv := by
          simp only [isDistinct] at hdist'; omega
        omega
      have hbv_lt_a : bv < a := by
        have : b (j₀ - 1) = bv := hconst_lj₀ (j₀ - 1) (by omega) (by omega)
        omega
      have hbv_3h : 3 * h < bv := hL₁_b l hl_L₁
      have hSdiff : pSum b j₀ = pSum b l + (j₀ - l) * bv :=
        pSum_diff_eq_const b (Nat.le_of_lt hlj₀) hconst_lj₀
      -- Compare `R.max' hRne` via both descriptions of `R`
      have hmax1 : R.max' hRne = pSum b j₀ - a - E.min' hEne := by
        apply le_antisymm
        · rcases Finset.mem_image.mp (Finset.max'_mem R hRne) with ⟨e, heE, heq⟩
          have hle := Finset.min'_le E e heE
          have ⟨_, heh⟩ := hH_le e (hEH heE)
          omega
        · exact Finset.le_max' R _ (Finset.mem_image.mpr ⟨E.min' hEne, Finset.min'_mem E hEne, rfl⟩)
      have hmax2 : R.max' hRne = pSum b l - E'.min' hE'ne := by
        apply le_antisymm
        · have hmem : R.max' hRne ∈ E'.image (fun e => pSum b l - e) := hR_eq ▸ Finset.max'_mem R hRne
          rcases Finset.mem_image.mp hmem with ⟨e, heE', heq⟩
          have hle := Finset.min'_le E' e heE'
          have hleS := hE'_le e heE'
          omega
        · have hmem : pSum b l - E'.min' hE'ne ∈ R := by
            rw [hR_eq]; exact Finset.mem_image.mpr ⟨E'.min' hE'ne, Finset.min'_mem E' hE'ne, rfl⟩
          exact Finset.le_max' R _ hmem
      -- Apply Lemma 7 to `(l, j₀, E')` with `m = j₀`
      have he'minH : E'.min' hE'ne ∈ H := hE'H (Finset.min'_mem E' hE'ne)
      have hjump' : a - bv ≤ E'.min' hE'ne := by
        rw [← hbj₀]
        exact lemma7_jump hbmono hT_comp hlj₀ hlj₀
          ((hH_iff _).mp he'minH).2 ((hH_iff _).mp he'minH).1 (by omega)
          hconst_lj₀ (hst'.2.2.2 _ (Finset.min'_mem E' hE'ne))
      have hemin_le : E.min' hEne ≤ h := (hH_le _ (hEH (Finset.min'_mem E hEne))).2
      have he'min_leS := hE'_le _ (Finset.min'_mem E' hE'ne)
      have hrel : E'.min' hE'ne + (j₀ - l) * bv = E.min' hEne + a := by omega
      have hstep1 : j₀ - l = 1 := by
        by_contra hne
        have hge2 : 2 ≤ j₀ - l := by omega
        have h2b : 2 * bv ≤ (j₀ - l) * bv := Nat.mul_le_mul_right bv hge2
        omega
      rw [hstep1, one_mul] at hrel
      omega

/-- Theorem 2 (Central-Interval Theorem): if `b` is monotone, positive, unbounded, complete with
threshold `T₀ ≥ 1`, and has diverging prefix slack `S_k - b_k → ∞`, then `[T₀, S_k - T₀] ⊆ P_k`
for all sufficiently large `k`. -/
private theorem central_interval {b : ℕ → ℕ} (hbmono : Monotone b)
    (hbpos : ∀ r, 1 ≤ b r) (hbunb : ∀ M, ∃ k, M < b k)
    (hslack : ∀ M, ∃ K, ∀ k ≥ K, b k + M ≤ pSum b k)
    {T₀ : ℕ} (hT₀_pos : 1 ≤ T₀) (hT₀ : ∀ x ≥ T₀, x ∈ subseqSums' b) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ x, T₀ ≤ x → x + T₀ ≤ pSum b k → x ∈ pSet b k := by
  classical
  set H := (Finset.range T₀).filter (fun u => u ∉ subseqSums' b)
  by_cases hHne : H.Nonempty
  · set h := H.max' hHne
    set T := h + 1
    have hH_le : ∀ u ∈ H, 1 ≤ u ∧ u ≤ h := by
      intro u hu
      have h1 : 1 ≤ u := by
        by_contra hu0
        have hu_eq : u = 0 := by omega
        exact (Finset.mem_filter.mp hu).2 (hu_eq ▸ ⟨∅, by simp⟩)
      exact ⟨h1, Finset.le_max' H u hu⟩
    have hh_pos : 1 ≤ h := (hH_le h (Finset.max'_mem H hHne)).1
    have hT_le : T ≤ T₀ := by
      have : h < T₀ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem H hHne)).1
      omega
    have hT_comp : ∀ u ≥ T, u ∈ subseqSums' b := by
      intro u hu
      by_cases huT₀ : u ≥ T₀
      · exact hT₀ u huT₀
      · by_contra hnot
        have huH : u ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
        have := (hH_le u huH).2
        omega
    have hH_iff : ∀ u, u ∈ H ↔ u < T ∧ u ∉ subseqSums' b := by
      intro u
      constructor
      · intro hu
        have := (hH_le u hu).2
        exact ⟨by omega, (Finset.mem_filter.mp hu).2⟩
      · rintro ⟨hult, hunot⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hunot⟩
    -- Induction on `d`: no state with `j ≥ J(d)` has `(h+1)*(H.card+1) - phi < d`.
    have hind : ∀ d : ℕ, ∃ J : ℕ, ∀ j k E, J ≤ j → isState b H j k E →
        d ≤ (h + 1) * (H.card + 1) - phi b h j k E := by
      intro d
      induction d with
      | zero => exact ⟨0, fun _ _ _ _ _ => Nat.zero_le _⟩
      | succ d ih =>
        obtain ⟨L, hL⟩ := ih
        obtain ⟨J, hJ⟩ := state_transition hbmono hbpos hbunb hslack rfl hh_pos
          hT_comp hH_iff hH_le L
        refine ⟨J, fun j k E hj hst => ?_⟩
        obtain ⟨l, j', E', hlL, hst', hphi_lt⟩ := hJ j k E hj hst
        have h1 := hL l j' E' hlL hst'
        have h2 := phi_le hH_le hst'
        omega
    obtain ⟨Jstar, hJstar⟩ := hind ((h + 1) * (H.card + 1) + 1)
    have hno_state : ∀ j k E, Jstar ≤ j → ¬ isState b H j k E := by
      intro j k E hj hst
      have := hJstar j k E hj hst
      omega
    obtain ⟨K, hK⟩ := hbunb (pSum b Jstar)
    refine ⟨K, fun k hk x hxlo hxhi => ?_⟩
    by_contra hnot
    have hxk : b k ≤ x := by
      by_contra hlt; push Not at hlt
      exact hnot (mem_pSet_of_lt_term hbmono (hT₀ x hxlo) hlt)
    obtain ⟨j, hjk, u, hunot, hxu⟩ := lemma6_cut hbmono (by omega) hnot
    have hu_lt : u < T := by
      by_contra hge; push Not at hge
      exact hunot (hT_comp u hge)
    have huH : u ∈ H := (hH_iff u).mpr ⟨hu_lt, hunot⟩
    have hj_lt : j < k := by
      by_contra hge; push Not at hge
      have heq : j = k := le_antisymm hjk hge
      rw [heq] at hxu
      omega
    have hj_ge : Jstar ≤ j := by
      by_contra hlt; push Not at hlt
      have h1 : pSum b j < pSum b Jstar := pSum_strictMono b hbpos hlt
      have h2 : b K ≤ b k := hbmono hk
      omega
    apply hno_state j k {u} hj_ge
    refine ⟨hj_lt, Finset.singleton_nonempty u, Finset.singleton_subset_iff.mpr huH, ?_⟩
    intro e he
    rw [Finset.mem_singleton.mp he]
    have heq : pSum b j - u = x := by omega
    rwa [heq]
  · -- `H = ∅`: every natural number is in `subseqSums' b`!
    refine ⟨0, fun k _ x _ hxhi => ?_⟩
    by_contra hnot
    obtain ⟨_, _, u, hunot, _⟩ := lemma6_cut hbmono (by omega) hnot
    by_cases huT₀ : u ≥ T₀
    · exact hunot (hT₀ u huT₀)
    · exact hHne ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hunot⟩⟩

end CentralInterval

/-! ### Section 6: Lemma 4 (Pair deletion creates arbitrarily late gaps of length `> C`) -/

private lemma lemma4_pair_gaps {b : ℕ → ℕ} (hbmono : Monotone b)
    (hbpos : ∀ r, 1 ≤ b r) (hbunb : ∀ M, ∃ k, M < b k)
    (hdel_min : ∀ j, ¬ IsAddCompleteNatSeq' (Function.updateFinset b {j} 0))
    {T : ℕ} (hT_pos : 1 ≤ T)
    {K : ℕ} (hCI : ∀ k ≥ K, ∀ x, T ≤ x → x + T ≤ pSum b k → x ∈ pSet b k)
    (C : ℕ) :
    ∃ i j : ℕ, i < j ∧
      ∀ N : ℕ, ∃ y ≥ N, ∀ c ≤ C,
        y - c ∉ subseqSums' (Function.updateFinset b {i, j} 0) := by
  classical
  obtain ⟨i, hi⟩ := hbunb (2 * T + C)
  -- Pick `k > i` with `k ≥ K` and `2 * T ≤ pSum b k`
  set k := max (max K (i + 1)) (2 * T)
  have hkK : K ≤ k := by omega
  have hik : i < k := by omega
  have hSk_ge : 2 * T ≤ pSum b k := by
    calc 2 * T ≤ k := by omega
      _ = ∑ _r ∈ Finset.range k, 1 := by simp
      _ ≤ pSum b k := Finset.sum_le_sum fun r _ => hbpos r
  have hbi_le_Sk : b i ≤ pSum b k :=
    Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hik)
  refine ⟨i, k, hik, fun N => ?_⟩
  -- Define tail sums `Q` from index `k` onward excluding `k` (i.e. indices `> k`).
  let Q : Set ℕ := { q | ∃ U : Finset ℕ, (∀ r ∈ U, k < r) ∧ q = ∑ r ∈ U, b r }
  have hPQ : ∀ p ∈ pSet b k, ∀ q ∈ Q, p + q ∈ subseqSums' (Function.updateFinset b {k} 0) := by
    rintro p ⟨A, hA, rfl⟩ q ⟨U, hU, rfl⟩
    rw [mem_subseqSums'_updateFinset_iff]
    have hdisj_AU : Disjoint A U := by
      rw [Finset.disjoint_left]; intro r hrA hrU
      have := Finset.mem_range.mp (hA hrA)
      have := hU r hrU
      omega
    refine ⟨A ∪ U, ?_, ?_⟩
    · rw [Finset.disjoint_singleton_right, Finset.mem_union]
      rintro (hkA | hkU)
      · exact (lt_irrefl k) (Finset.mem_range.mp (hA hkA))
      · exact (lt_irrefl k) (hU k hkU)
    · rw [Finset.sum_union hdisj_AU]
  -- Pick `r₀ > k` with `b r₀ ≥ N` (so `b r₀ ∈ Q`).
  obtain ⟨r1, hr1⟩ := hbunb N
  set r₀ := max (k + 1) r1
  have hbr₀_Q : b r₀ ∈ Q := ⟨{r₀}, fun r hr => by rw [Finset.mem_singleton.mp hr]; omega, by simp⟩
  have hbr₀_ge : N < b r₀ := lt_of_lt_of_le hr1 (hbmono (by omega))
  -- Since `b \ {k}` is incomplete, pick `x ≥ b r₀ + T` missing from `b \ {k}`.
  obtain ⟨x, hxge, hxnot⟩ := (not_isAddComplete_iff _).mp (hdel_min k) (b r₀ + T)
  set Qle := (Finset.range (x - T + 1)).filter (fun q => q ∈ Q)
  have hQle_ne : Qle.Nonempty :=
    ⟨b r₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbr₀_Q⟩⟩
  set q := Qle.max' hQle_ne
  have hq_mem : q ∈ Q := (Finset.mem_filter.mp (Finset.max'_mem Qle hQle_ne)).2
  have hq_le : q ≤ x - T := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem Qle hQle_ne)).1
    omega
  have hq_ge : b r₀ ≤ q :=
    Finset.le_max' Qle (b r₀) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbr₀_Q⟩)
  -- Show `x - q > pSum b k - T`
  have hxq_gt : pSum b k - T < x - q := by
    by_contra hle; push Not at hle
    have hp : x - q ∈ pSet b k := hCI k hkK (x - q) (by omega) (by omega)
    have hmem := hPQ (x - q) hp q hq_mem
    rw [show x - q + q = x by omega] at hmem
    exact hxnot hmem
  -- Every `q' ∈ Q` with `q' > q` satisfies `q' > x - T`
  have hQ_gap : ∀ q' ∈ Q, q < q' → x - T < q' := by
    intro q' hq' hgt
    by_contra hle; push Not at hle
    have hmem : q' ∈ Qle := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq'⟩
    have := Finset.le_max' Qle q' hmem
    omega
  -- Target `y = q + (pSum b k - b i) + 1 + C`
  set y := q + (pSum b k - b i) + 1 + C
  refine ⟨y, by omega, fun c hc => ?_⟩
  rw [mem_subseqSums'_updateFinset_iff]
  rintro ⟨B, hdisj, hBsum⟩
  have hiB : i ∉ B := fun h => Finset.disjoint_left.mp hdisj h (by simp)
  have hkB : k ∉ B := fun h => Finset.disjoint_left.mp hdisj h (by simp)
  set Blo := B.filter (fun r => r < k)
  set Bhi := B.filter (fun r => k < r)
  have hBsplit : B = Blo ∪ Bhi := by
    ext r; simp only [Blo, Bhi, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hr
      have hne : r ≠ k := fun h => hkB (h ▸ hr)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr ⟨hr, h⟩
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
  have hdisj_lh : Disjoint Blo Bhi := by
    rw [Finset.disjoint_left]; intro r h1 h2
    simp only [Blo, Bhi, Finset.mem_filter] at h1 h2; omega
  have hsum_split : y - c = (∑ r ∈ Blo, b r) + ∑ r ∈ Bhi, b r := by
    rw [hBsum, hBsplit, Finset.sum_union hdisj_lh]
  have hlo_le : ∑ r ∈ Blo, b r ≤ pSum b k - b i := by
    have hsub : Blo ⊆ (Finset.range k).erase i := by
      intro r hr
      obtain ⟨hrB, hrk⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_erase.mpr ⟨fun h => hiB (h ▸ hrB), Finset.mem_range.mpr hrk⟩
    have hle := Finset.sum_le_sum_of_subset (f := b) hsub
    have her := Finset.add_sum_erase (Finset.range k) b (Finset.mem_range.mpr hik)
    change b i + ∑ r ∈ (Finset.range k).erase i, b r = pSum b k at her
    omega
  set q' := ∑ r ∈ Bhi, b r
  have hq'_Q : q' ∈ Q := ⟨Bhi, fun r hr => (Finset.mem_filter.mp hr).2, rfl⟩
  have hsum_split' : q + (pSum b k - b i) + 1 + C - c = (∑ r ∈ Blo, b r) + q' := hsum_split
  by_cases hq'le : q' ≤ q
  · omega
  · have hq'_gt := hQ_gap q' hq'_Q (by omega)
    omega

/-! ### Section 7: Putting everything together for `erdos_348` -/

private lemma erdos_348_le_one {m n : ℕ} (hmn : m < n) {a : ℕ → ℕ} (ha : Monotone a)
    (h1 : ∀ s : Finset ℕ, s.card = m → IsAddCompleteNatSeq' (Function.updateFinset a s 0))
    (h2 : ∀ t : Finset ℕ, t.card = n → ¬ IsAddCompleteNatSeq' (Function.updateFinset a t 0)) :
    m ≤ 1 := by
  classical
  by_contra hm2
  push Not at hm2
  -- First, `a` itself is complete (since `∅ ⊆ Finset.range m`).
  have ha_comp : IsAddCompleteNatSeq' a := by
    have h0 := isAddComplete_updateFinset_anti (Finset.empty_subset (Finset.range m))
      (h1 (Finset.range m) (Finset.card_range m))
    simpa [Function.updateFinset] using h0
  -- Hence `a` is unbounded.
  have ha_unb : ∀ M, ∃ k, M < a k :=
    monotone_unbounded_of_delete_incomplete ha ha_comp h2
  -- Also deleting any single index leaves `a` complete (since `1 ≤ m`).
  have ha_del1 : ∀ i : ℕ, IsAddCompleteNatSeq' (Function.updateFinset a {i} 0) := by
    intro i
    obtain ⟨s, his, hscard⟩ := exists_superset_card {i} (show ({i} : Finset ℕ).card ≤ m by simp; omega)
    exact isAddComplete_updateFinset_anti his (h1 s hscard)
  -- Pick maximal `d < n` for which some `D` of card `d` leaves `a` complete.
  set goodD := (Finset.range n).filter (fun d =>
    ∃ D : Finset ℕ, D.card = d ∧ IsAddCompleteNatSeq' (Function.updateFinset a D 0))
  have hgood_ne : goodD.Nonempty :=
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmn,
      ⟨Finset.range m, Finset.card_range m, h1 (Finset.range m) (Finset.card_range m)⟩⟩⟩
  set dmax := goodD.max' hgood_ne
  obtain ⟨D₀, hD₀_card, hD₀_comp⟩ := (Finset.mem_filter.mp (Finset.max'_mem goodD hgood_ne)).2
  have hD₀_max : ∀ u ∉ D₀, ¬ IsAddCompleteNatSeq' (Function.updateFinset a (insert u D₀) 0) := by
    intro u hu hcomp
    have hcard : (insert u D₀).card = dmax + 1 := by
      rw [Finset.card_insert_of_notMem hu, hD₀_card]
    have hd_lt : dmax < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem goodD hgood_ne)).1
    by_cases hlt : dmax + 1 < n
    · have hmem : dmax + 1 ∈ goodD :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ⟨insert u D₀, hcard, hcomp⟩⟩
      have := Finset.le_max' goodD (dmax + 1) hmem
      omega
    · have heq : dmax + 1 = n := by omega
      exact h2 (insert u D₀) (heq ▸ hcard) hcomp
  -- Remove `D₀` and all zero terms of `a`.
  obtain ⟨K_pos, hK_pos⟩ := ha_unb 0
  set Z := (Finset.range K_pos).filter (fun r => a r = 0)
  have hZ_all : ∀ r, a r = 0 → r ∈ Z := by
    intro r hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hr⟩
    by_contra hge; push Not at hge
    have := ha hge
    omega
  set E₀ := D₀ ∪ Z
  set efn := enumCompl E₀
  set b : ℕ → ℕ := fun r => a (efn r)
  have hbmono : Monotone b := fun _ _ h => ha ((enumCompl_strictMono E₀).monotone h)
  have hbpos : ∀ r, 1 ≤ b r := by
    intro r
    have hnotZ : efn r ∉ Z := fun h => enumCompl_notMem E₀ r (Finset.mem_union_right _ h)
    have hne : a (efn r) ≠ 0 := fun h => hnotZ (hZ_all _ h)
    change 1 ≤ a (efn r)
    omega
  have hbunb : ∀ M, ∃ k, M < b k := by
    intro M
    obtain ⟨k0, hk0⟩ := ha_unb M
    refine ⟨k0, lt_of_lt_of_le hk0 (ha ((enumCompl_strictMono E₀).id_le k0))⟩
  -- Helper: relating `subseqSums'` of `b \ S` and `a \ (D₀ ∪ S.image efn)`.
  have hsubseq_eq : ∀ S : Finset ℕ,
      subseqSums' (Function.updateFinset b S 0) =
      subseqSums' (Function.updateFinset a (D₀ ∪ S.image efn) 0) := by
    intro S
    ext x
    rw [mem_subseqSums'_updateFinset_iff, mem_subseqSums'_updateFinset_iff]
    constructor
    · rintro ⟨B, hdisj, rfl⟩
      refine ⟨B.image efn, ?_, ?_⟩
      · rw [Finset.disjoint_union_right]
        refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro u hu huD₀
          rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩
          exact enumCompl_notMem E₀ r (Finset.mem_union_left _ huD₀)
        · rw [Finset.disjoint_left]
          intro u hu1 hu2
          rcases Finset.mem_image.mp hu1 with ⟨r1, hr1, rfl⟩
          rcases Finset.mem_image.mp hu2 with ⟨r2, hr2, heq⟩
          have hr_eq : r1 = r2 := (enumCompl_strictMono E₀).injective heq.symm
          exact Finset.disjoint_left.mp hdisj hr1 (hr_eq ▸ hr2)
      · rw [Finset.sum_image (fun _ _ _ _ h => (enumCompl_strictMono E₀).injective h)]
    · rintro ⟨B, hdisj, rfl⟩
      set Bpos := B \ Z
      have hBpos_notE₀ : ∀ u ∈ Bpos, u ∉ E₀ := by
        intro u hu huE₀
        obtain ⟨huB, huZ⟩ := Finset.mem_sdiff.mp hu
        rcases Finset.mem_union.mp huE₀ with huD₀ | huZ'
        · exact Finset.disjoint_left.mp hdisj huB (Finset.mem_union_left _ huD₀)
        · exact huZ huZ'
      have hex_pre : ∀ u ∈ Bpos, ∃ r, efn r = u := fun u hu => enumCompl_surj E₀ (hBpos_notE₀ u hu)
      set B' := Bpos.attach.image (fun u => Classical.choose (hex_pre u.1 u.2))
      have hB'_img : B'.image efn = Bpos := by
        ext u
        simp only [B', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨r, ⟨v, hv, rfl⟩, rfl⟩
          rw [Classical.choose_spec (hex_pre v hv)]
          exact hv
        · intro hu
          exact ⟨Classical.choose (hex_pre u hu), ⟨u, hu, rfl⟩, Classical.choose_spec (hex_pre u hu)⟩
      refine ⟨B', ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro r hrB' hrS
        have hu : efn r ∈ Bpos := hB'_img ▸ Finset.mem_image.mpr ⟨r, hrB', rfl⟩
        exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp hu).1
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hrS, rfl⟩))
      · have hsum1 : ∑ r ∈ B', b r = ∑ u ∈ Bpos, a u := by
          rw [← hB'_img, Finset.sum_image (fun _ _ _ _ h => (enumCompl_strictMono E₀).injective h)]
        rw [hsum1]
        have hsplit : B = Bpos ∪ (B ∩ Z) := by
          ext u; simp only [Bpos, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hdisj_bz : Disjoint Bpos (B ∩ Z) :=
          Disjoint.mono_right Finset.inter_subset_right disjoint_sdiff_left
        have hZ0 : ∑ u ∈ B ∩ Z, a u = 0 :=
          Finset.sum_eq_zero fun u hu => (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
        conv_lhs => rw [hsplit]
        rw [Finset.sum_union hdisj_bz, hZ0, add_zero]
  -- `b` is complete.
  have hb_comp : IsAddCompleteNatSeq' b := by
    have h0 := hsubseq_eq ∅
    rw [Finset.image_empty, Finset.union_empty, Function.updateFinset_empty] at h0
    simpa [IsAddCompleteNatSeq', h0] using hD₀_comp
  -- `b` is deletion-minimal.
  have hb_del_min : ∀ j, ¬ IsAddCompleteNatSeq' (Function.updateFinset b {j} 0) := by
    intro j
    have h0 := hsubseq_eq {j}
    rw [Finset.image_singleton, Finset.union_comm, Finset.singleton_union] at h0
    have hnot := hD₀_max (efn j) (fun h => enumCompl_notMem E₀ j (Finset.mem_union_left _ h))
    simpa [IsAddCompleteNatSeq', h0] using hnot
  -- Diverging slack for `b` (Lemma 3).
  have ha_slack := diverging_slack_of_delete_one_complete ha ha_unb ha_del1
  have hb_slack : ∀ M, ∃ K, ∀ k ≥ K, b k + M ≤ pSum b k := by
    intro M
    set C₀ := ∑ r ∈ E₀, a r
    obtain ⟨K, hK⟩ := ha_slack (M + C₀)
    refine ⟨K, fun k hk => ?_⟩
    have hek : K ≤ efn k := le_trans hk ((enumCompl_strictMono E₀).id_le k)
    have h1 := hK (efn k) hek
    have hsub := range_enumCompl_subset E₀ k
    have h2 : ∑ r ∈ Finset.range (efn k), a r ≤ pSum b k + C₀ := by
      have hu : ∑ r ∈ (Finset.range k).image efn ∪ E₀, a r ≤
          (∑ r ∈ (Finset.range k).image efn, a r) + C₀ := by
        have h := Finset.sum_union_inter (s₁ := (Finset.range k).image efn) (s₂ := E₀) (f := a)
        omega
      calc ∑ r ∈ Finset.range (efn k), a r
          ≤ ∑ r ∈ (Finset.range k).image efn ∪ E₀, a r := Finset.sum_le_sum_of_subset hsub
        _ ≤ (∑ r ∈ (Finset.range k).image efn, a r) + C₀ := hu
        _ = pSum b k + C₀ := by
            rw [Finset.sum_image (fun _ _ _ _ h => (enumCompl_strictMono E₀).injective h)]
            rfl
    change a (efn k) + M ≤ pSum b k
    omega
  -- Apply Theorem 2 (Central-Interval Theorem) to `b`.
  obtain ⟨T₀', hT₀'⟩ := (isAddComplete_iff b).mp hb_comp
  set T₀ := max T₀' 1
  have hT₀ : ∀ x ≥ T₀, x ∈ subseqSums' b := fun x hx => hT₀' x (by omega)
  obtain ⟨K_ci, hCI⟩ := central_interval hbmono hbpos hbunb hb_slack (by omega) hT₀
  -- Apply Lemma 4 with `C = ∑ r ∈ D₀, a r`.
  set C := ∑ r ∈ D₀, a r
  obtain ⟨i, j, hij, hgap⟩ := lemma4_pair_gaps hbmono hbpos hbunb hb_del_min (by omega) hCI C
  -- Show `a \ {efn i, efn j}` is incomplete.
  have hpair_inc : ¬ IsAddCompleteNatSeq' (Function.updateFinset a {efn i, efn j} 0) := by
    rw [not_isAddComplete_iff]
    intro N
    obtain ⟨y, hyN, hygap⟩ := hgap N
    refine ⟨y, hyN, ?_⟩
    rw [mem_subseqSums'_updateFinset_iff]
    rintro ⟨B, hdisj, hyB⟩
    set B1 := B ∩ D₀
    set B2 := B \ D₀
    have hBsplit : B = B2 ∪ B1 := by
      ext r; simp only [B1, B2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hdisj12 : Disjoint B2 B1 :=
      Disjoint.mono_right Finset.inter_subset_right disjoint_sdiff_left
    set c := ∑ r ∈ B1, a r
    have hc_le : c ≤ C := Finset.sum_le_sum_of_subset Finset.inter_subset_right
    have hy_sub : y - c = ∑ r ∈ B2, a r := by
      rw [hyB, hBsplit, Finset.sum_union hdisj12]; omega
    have hmem_a : y - c ∈ subseqSums' (Function.updateFinset a (D₀ ∪ ({i, j} : Finset ℕ).image efn) 0) := by
      rw [mem_subseqSums'_updateFinset_iff]
      refine ⟨B2, ?_, hy_sub⟩
      rw [Finset.disjoint_union_right]
      refine ⟨disjoint_sdiff_left, ?_⟩
      have himg : ({i, j} : Finset ℕ).image efn = {efn i, efn j} := by
        simp [Finset.image_insert, Finset.image_singleton]
      rw [himg]
      exact Disjoint.mono_left Finset.sdiff_subset hdisj
    rw [← hsubseq_eq {i, j}] at hmem_a
    exact hygap c hc_le hmem_a
  -- Extend `{efn i, efn j}` (card 2) to a finset `s` of card `m ≥ 2`, contradicting `h1`.
  have hpair_card : ({efn i, efn j} : Finset ℕ).card = 2 := by
    rw [Finset.card_pair]
    exact ne_of_lt ((enumCompl_strictMono E₀) hij)
  obtain ⟨s, hsub_s, hcard_s⟩ :=
    exists_superset_card ({efn i, efn j} : Finset ℕ) (show ({efn i, efn j} : Finset ℕ).card ≤ m by omega)
  exact hpair_inc (isAddComplete_updateFinset_anti hsub_s (h1 s hcard_s))

end Proof

theorem erdos_348 :
    { (m, n) | (m) (n) (_ : m < n) (a : ℕ → ℕ) (_ : Monotone a)
      (_ : ∀ s, s.card = m → IsAddCompleteNatSeq' (Function.updateFinset a s 0))
        (_ : ∀ t, t.card = n → ¬IsAddCompleteNatSeq' (Function.updateFinset a t 0)) } =
    erdos_348.answer := by
  ext ⟨m, n⟩
  simp only [Set.mem_ofPred_eq, erdos_348.answer, Prod.mk.injEq]
  constructor
  · rintro ⟨m', n', hmn, a, ha, h1, h2, rfl, rfl⟩
    exact ⟨hmn, Proof.erdos_348_le_one hmn ha h1 h2⟩
  · rintro ⟨hmn, hm1⟩
    refine ⟨m, n, hmn, ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl
    · -- `m = 0, n ≥ 1`: powers of 2
      refine ⟨fun k => 2 ^ k, fun _ _ h => Nat.pow_le_pow_right (by decide) h, ?_, ?_, rfl, rfl⟩
      · intro s hs
        have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
        subst hs0
        simpa [Function.updateFinset_empty] using Proof.pow_two_complete
      · intro t ht hcomp
        have htne : t.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i, hi⟩ := htne
        exact Proof.pow_two_delete_one_incomplete i
          (Proof.isAddComplete_updateFinset_anti (Finset.singleton_subset_iff.mpr hi) hcomp)
    · -- `m = 1, n ≥ 2`: Fibonacci sequence
      refine ⟨Proof.fibSeq, Proof.fibSeq_mono, ?_, ?_, rfl, rfl⟩
      · intro s hs
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hs
        exact Proof.fibSeq_delete_one_complete j
      · intro t ht hcomp
        have h2 : 1 < t.card := by omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact Proof.fibSeq_delete_two_incomplete hlt
            (Proof.isAddComplete_updateFinset_anti
              (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)) hcomp)
        · exact Proof.fibSeq_delete_two_incomplete hgt
            (Proof.isAddComplete_updateFinset_anti
              (Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hu)) hcomp)

end Erdos348
