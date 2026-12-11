import Tlog.Proofs.Steps

/-!
# The run lemma: the §4.4.3 loop computes `consEval`

For a subtree `[lo, hi)` of a tree with last index `g = n - 1`, steps 6 to 8
of §4.4.3, started from the truncated state at level `t`, consume the proof
exactly as `consEval` does, level by level.

The induction runs over the nodes `Y = [y, y + M)` on the path that
`SUBTREE_SUBPROOF` walks. `Y` is either a full node, or it ends at `n`.
Below the first split of `[lo, hi)` (`b = false`) the walk follows the
right edge of `[lo, hi)`. The truncation level `t` is then the lowest set
bit of `hi - lo`.
-/

namespace Tlog

variable {α : Type}

theorem dvd_add_mod {n a b : Nat} (h : n ∣ a) : (a + b) % n = b % n := by
  obtain ⟨c, rfl⟩ := h
  exact Nat.mul_add_mod _ _ _

theorem two_pow_mod_eq {a t : Nat} (h : 2 ^ a % 2 ^ (t + 1) = 2 ^ t) : a = t := by
  rcases Nat.lt_or_ge a (t + 1) with h1 | h1
  · rw [Nat.mod_eq_of_lt (two_pow_lt_two_pow_iff.2 h1)] at h
    exact two_pow_inj h
  · have : 2 ^ (t + 1) ∣ 2 ^ a := two_pow_dvd_two_pow_iff.2 h1
    rw [Nat.mod_eq_zero_of_dvd this] at h
    exact absurd h.symm (Nat.ne_of_gt (Nat.two_pow_pos t))

theorem not_isPow2_between {x j : Nat} (h1 : 2 ^ j < x) (h2 : x < 2 * 2 ^ j) : ¬ IsPow2 x := by
  rintro ⟨i, rfl⟩
  rw [← two_pow_succ'] at h2
  have := two_pow_lt_two_pow_iff.1 h1
  have := two_pow_lt_two_pow_iff.1 h2
  omega

/-- If `x` has lowest set bit `t` and `2^j < x < 2^(j+1)`, then `t < j`. -/
theorem lowbit_lt {x j t : Nat} (h : x % 2 ^ (t + 1) = 2 ^ t) (h1 : 2 ^ j < x)
    (h2 : x < 2 * 2 ^ j) : t + 1 ≤ j := by
  apply Classical.byContradiction
  intro hc
  have hle : 2 * 2 ^ j ≤ 2 ^ (t + 1) := by
    rw [← two_pow_succ']; exact two_pow_le_two_pow_iff.2 (by omega)
  rw [Nat.mod_eq_of_lt (by omega)] at h
  subst h
  exact not_isPow2_between h1 h2 ⟨t, rfl⟩

theorem clog2_le_of_le {m j : Nat} (h : m ≤ 2 ^ j) : clog2 m ≤ j := by
  have := bitCeil_le_two_pow h
  rw [bitCeil_eq_two_pow] at this
  exact two_pow_le_two_pow_iff.1 this

theorem le_two_pow_clog2 (m : Nat) : m ≤ 2 ^ clog2 m := by
  have := le_bitCeil m; rwa [bitCeil_eq_two_pow] at this

theorem initLoop_eq (H : HashInput α → α) (rest : List α) (fn tn : Nat) (h : α) :
    initLoop H rest fn fn tn h = consLoop H rest fn fn tn h h := by
  simp [initLoop]

theorem initLoop_ne (H : HashInput α → α) (c : α) (rest : List α) (fn sn tn : Nat) (h : α)
    (hne : fn ≠ sn) : initLoop H (c :: rest) fn sn tn h = consLoop H rest fn sn tn c c := by
  simp [initLoop, hne]

theorem run (H : HashInput α → α) (lo hi g t : Nat)
    (hlt : lo < hi) (hhi : hi ≤ g + 1) (hv : bitCeil (hi - lo) ∣ lo)
    (hT : (IsPow2 (hi - lo) ∨ hi = g + 1) → t = clog2 (hi - lo))
    (hT' : ¬ (IsPow2 (hi - lo) ∨ hi = g + 1) → (hi - lo) % 2 ^ (t + 1) = 2 ^ t) :
    ∀ (M y lo' : Nat) (b : Bool) (p rest : List α) (h : α),
      1 ≤ M → 2 ^ clog2 M ∣ y → y + M ≤ g + 1 → (M = 2 ^ clog2 M ∨ y + M = g + 1) →
      hi ≤ y + M →
      (b = true → y ≤ lo ∧ lo' = lo - y) →
      (b = false → lo' = 0 ∧ lo < y ∧ y < hi ∧ hi ≤ g ∧ 2 ^ (t + 1) ∣ y - lo ∧
          (hi - lo) % 2 ^ (t + 1) = 2 ^ t) →
      p.length = consLen lo' (hi - y) M b →
      initLoop H (p ++ rest) (lo / 2 ^ t) ((hi - 1) / 2 ^ t) (g / 2 ^ t) h =
        (consEval H lo' (hi - y) M b p h).bind fun r =>
          consLoop H rest (lo / 2 ^ clog2 M) ((hi - 1) / 2 ^ clog2 M) (g / 2 ^ clog2 M) r.1 r.2 := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
  intro y lo' b p rest h hM hy hyM hedge hhiM hbt hbf hlen
  have hhy : y < hi := by
    cases b
    · exact (hbf rfl).2.2.1
    · have := (hbt rfl).1; omega
  have hMle := le_two_pow_clog2 M
  by_cases hw : lo' = 0 ∧ hi - y = M
  · -- Base cases: `[lo', hi')` is all of `Y`.
    obtain ⟨hlo0, hhiy⟩ := hw
    rw [hlo0, hhiy] at hlen ⊢
    rw [consLen_whole] at hlen
    have hblock : (hi - 1) / 2 ^ clog2 M = y / 2 ^ clog2 M :=
      div_two_pow_eq_of_lt hy (by omega) (by omega)
    cases b with
    | false =>
      obtain ⟨_, hloy, _, hhig, hdvd, hmod⟩ := hbf rfl
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 (by simpa using hlen)
      have hpow : M = 2 ^ clog2 M := by rcases hedge with h' | h' <;> omega
      have htJ : t = clog2 M := by
        have : hi - lo = (y - lo) + 2 ^ clog2 M := by omega
        rw [this, dvd_add_mod hdvd] at hmod
        exact (two_pow_mod_eq hmod).symm
      rw [htJ, consEval_whole_false_single]
      simp only [Option.bind_some]
      have hne : lo / 2 ^ clog2 M ≠ (hi - 1) / 2 ^ clog2 M := by
        rw [hblock]; exact Nat.ne_of_lt (div_lt_div_of_dvd hy hloy)
      exact initLoop_ne H c rest _ _ _ h hne
    | true =>
      obtain ⟨hyl, hlo'⟩ := hbt rfl
      have hlo : lo = y := by omega
      have hp : p = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hp
      have htJ : t = clog2 M := by
        rw [hT (by rcases hedge with h' | h'
                   · left; rw [show hi - lo = M by omega, h']; exact ⟨_, rfl⟩
                   · right; omega)]
        congr 1; omega
      rw [htJ, consEval_whole_true]
      simp only [↓reduceIte, Option.bind_some, List.nil_append]
      rw [hblock, hlo]
      exact initLoop_eq H rest _ _ h
  -- Recursive cases.
  have hlo'lt : lo' < hi - y := by
    cases b
    · rw [(hbf rfl).1]; omega
    · have := hbt rfl; omega
  have hM2 : 2 ≤ M := by
    apply Classical.byContradiction; intro hc; apply hw; omega
  obtain ⟨j, hJj⟩ : ∃ j, clog2 M = j + 1 := ⟨clog2 M - 1, by have := clog2_pos hM2; omega⟩
  have hk : largestPow2Lt M = 2 ^ j := by rw [largestPow2Lt_eq hM2, hJj]; rfl
  have hkb := largestPow2Lt_bounds hM2
  rw [hk] at hkb
  rw [hJj] at hy hMle hedge ⊢
  rw [two_pow_succ'] at hMle
  have hpj := Nat.two_pow_pos j
  rw [consLen_split lo' (hi - y) M b hw hM2] at hlen
  simp only [hk] at hlen
  rcases eq_nil_or_append_singleton p with rfl | ⟨q, x, rfl⟩
  · exfalso; simp only [List.length_nil] at hlen; split at hlen <;> (try split at hlen) <;> omega
  rw [consEval_split H lo' (hi - y) M b q x h hw hM2, List.append_assoc, List.singleton_append]
  simp only [hk, List.length_append, List.length_singleton] at hlen ⊢
  have hyj : 2 ^ j ∣ y := dvd_two_pow_of_le (Nat.le_succ j) hy
  split
  · -- `[lo', hi')` lies in the left child `[y, y + 2^j)`.
    rename_i hkl
    simp only [hkl, ↓reduceIte] at hlen
    have hih := ih (2 ^ j) hkb.1 y lo' b q (x :: rest) h (Nat.one_le_two_pow)
      (by rw [clog2_two_pow]; exact hyj) (by omega) (by left; rw [clog2_two_pow])
      (by omega) hbt hbf (by omega)
    rw [hih, clog2_two_pow]
    cases consEval H lo' (hi - y) (2 ^ j) b q h with
    | none => rfl
    | some r =>
      simp only [Option.bind_some, Option.map_some]
      exact consLoop_left_level H x rest lo hi g y j r.1 r.2 hy (by omega) (by omega) (by omega)
  rename_i hkl
  simp only [hkl, ↓reduceIte] at hlen
  -- The right child `[y + 2^j, y + M)`, of size `M - 2^j ≤ 2^j`.
  have hMk : M - 2 ^ j ≤ 2 ^ j := by omega
  have hjr : clog2 (M - 2 ^ j) ≤ j := clog2_le_of_le hMk
  have hMr := le_two_pow_clog2 (M - 2 ^ j)
  have hyr : 2 ^ clog2 (M - 2 ^ j) ∣ y + 2 ^ j :=
    Nat.dvd_add (dvd_two_pow_of_le (by omega) hy) (two_pow_dvd_two_pow_iff.2 hjr)
  have hedger : M - 2 ^ j = 2 ^ clog2 (M - 2 ^ j) ∨ y + 2 ^ j + (M - 2 ^ j) = g + 1 := by
    rcases hedge with h' | h'
    · left
      have : M - 2 ^ j = 2 ^ j := by rw [two_pow_succ'] at h'; omega
      rw [this, clog2_two_pow]
    · right; omega
  have hedge' : clog2 (M - 2 ^ j) = j ∨ g < y + 2 ^ j + 2 ^ clog2 (M - 2 ^ j) := by
    rcases hedge with h' | h'
    · left
      have : M - 2 ^ j = 2 ^ j := by rw [two_pow_succ'] at h'; omega
      rw [this, clog2_two_pow]
    · right; omega
  have hsub : hi - y - 2 ^ j = hi - (y + 2 ^ j) := Nat.sub_sub _ _ _
  split
  · -- `[lo', hi')` lies in the right child.
    rename_i hkr
    simp only [hkr, ↓reduceIte] at hlen
    have hbt' : b = true := by
      cases b
      · have := (hbf rfl).1; omega
      · rfl
    subst hbt'
    obtain ⟨hyl, hlo'⟩ := hbt rfl
    have hih := ih (M - 2 ^ j) (by omega) (y + 2 ^ j) (lo' - 2 ^ j) true q (x :: rest) h
      (by omega) hyr (by omega) hedger (by omega) (fun _ => ⟨by omega, by omega⟩)
      (fun h' => by cases h') (by rw [← hsub]; omega)
    rw [hsub, hih]
    cases consEval H (lo' - 2 ^ j) (hi - (y + 2 ^ j)) (M - 2 ^ j) true q h with
    | none => rfl
    | some r =>
      simp only [Option.bind_some, Option.map_some]
      rw [consLoop_right_level H x rest lo hi g y j _ r.1 r.2 hy hjr (by omega) (by omega)
        (by omega) hedge']
      have : ¬ lo < y + 2 ^ j := by omega
      simp only [this, ↓reduceIte]
  · -- `[lo', hi')` straddles the split: `lo' = 0`.
    rename_i hkr
    simp only [hkr, ↓reduceIte] at hlen
    have hlo'0 : lo' = 0 := by
      cases b
      · exact (hbf rfl).1
      · obtain ⟨hyl, hlo'⟩ := hbt rfl
        have hsz : hi - y - lo' = hi - lo := by omega
        have hd : bitCeil (hi - y - lo') ∣ lo' := by
          rw [hsz, hlo']
          refine Nat.dvd_sub hv ?_
          exact Nat.dvd_trans (bitCeil_dvd_two_pow (j := j + 1) (by rw [two_pow_succ']; omega)) hy
        exact straddle_lo_eq_zero (j := j) hd (by omega) (by omega)
    have hloy : lo ≤ y := by
      cases b
      · have := (hbf rfl).2.1; omega
      · have := hbt rfl; omega
    have hhig : hi ≤ g := by
      cases b
      · exact (hbf rfl).2.2.2.1
      · have : hi - y ≠ M := fun h' => hw ⟨hlo'0, h'⟩
        omega
    have hmod : (hi - lo) % 2 ^ (t + 1) = 2 ^ t := by
      cases b
      · exact (hbf rfl).2.2.2.2.2
      · have hlo : lo = y := by have := hbt rfl; omega
        apply hT'
        rintro (hp | hp)
        · exact not_isPow2_between (j := j) (by omega)
            (by have : hi - y ≠ M := fun h' => hw ⟨hlo'0, h'⟩
                omega) hp
        · omega
    have hdvd0 : 2 ^ (t + 1) ∣ y - lo := by
      cases b
      · exact (hbf rfl).2.2.2.2.1
      · have hlo : lo = y := by have := hbt rfl; omega
        rw [hlo, Nat.sub_self]; exact Nat.dvd_zero _
    have hlt' : hi - y < M := by
      have : hi - y ≠ M := fun h' => hw ⟨hlo'0, h'⟩
      omega
    have htj : t + 1 ≤ j := by
      have hm : (hi - y) % 2 ^ (t + 1) = 2 ^ t := by
        have : hi - lo = (y - lo) + (hi - y) := by omega
        rw [this, dvd_add_mod hdvd0] at hmod; exact hmod
      exact lowbit_lt hm (by omega) (by omega)
    have hdvd' : 2 ^ (t + 1) ∣ y + 2 ^ j - lo := by
      have : y + 2 ^ j - lo = (y - lo) + 2 ^ j := by omega
      rw [this]; exact Nat.dvd_add hdvd0 (two_pow_dvd_two_pow_iff.2 htj)
    have hih := ih (M - 2 ^ j) (by omega) (y + 2 ^ j) 0 false q (x :: rest) h
      (by omega) hyr (by omega) hedger (by omega) (fun h' => by cases h')
      (fun _ => ⟨rfl, by omega, by omega, hhig, hdvd', hmod⟩) (by rw [← hsub]; omega)
    rw [hsub, hih]
    cases consEval H 0 (hi - (y + 2 ^ j)) (M - 2 ^ j) false q h with
    | none => rfl
    | some r =>
      simp only [Option.bind_some, Option.map_some]
      rw [consLoop_right_level H x rest lo hi g y j _ r.1 r.2 hy hjr (by omega) (by omega)
        (by omega) hedge']
      have : lo < y + 2 ^ j := by omega
      simp only [this, ↓reduceIte]

end Tlog
