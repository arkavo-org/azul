import Tlog.Structure
import Tlog.Proofs.Run

/-!
# Theorem 8: which subtrees are tree nodes
-/

namespace Tlog

theorem isNode_valid' (n lo hi : Nat) (h : IsNode n lo hi) : Valid lo hi ∧ lo < hi ∧ hi ≤ n := by
  induction h with
  | root hn => exact ⟨⟨Nat.zero_le _, Nat.dvd_zero _⟩, hn, Nat.le_refl _⟩
  | @left lo hi _ h1 ih =>
    obtain ⟨⟨_, hv⟩, hlt, hn⟩ := ih
    have h2 : 2 ≤ hi - lo := h1
    have hb := largestPow2Lt_bounds h2
    have hpos := largestPow2Lt_pos (hi - lo)
    refine ⟨⟨by omega, ?_⟩, by omega, by omega⟩
    rw [Nat.add_sub_cancel_left, largestPow2Lt_eq h2, bitCeil_two_pow]
    rw [bitCeil_eq_two_pow] at hv
    exact Nat.dvd_trans (two_pow_dvd_two_pow_iff.2 (Nat.sub_le _ _)) hv
  | @right lo hi _ h1 ih =>
    obtain ⟨⟨_, hv⟩, hlt, hn⟩ := ih
    have h2 : 2 ≤ hi - lo := h1
    have hb := largestPow2Lt_bounds h2
    have hpos := largestPow2Lt_pos (hi - lo)
    refine ⟨⟨by omega, ?_⟩, by omega, hn⟩
    have hk := largestPow2Lt_eq h2
    have hbk : bitCeil (hi - (lo + largestPow2Lt (hi - lo))) ∣ largestPow2Lt (hi - lo) := by
      rw [hk]; exact bitCeil_dvd_two_pow (by omega)
    refine Nat.dvd_add (Nat.dvd_trans hbk ?_) hbk
    rw [bitCeil_eq_two_mul_largestPow2Lt h2] at hv
    exact Nat.dvd_trans (Nat.dvd_mul_left _ 2) hv

theorem isNode_shape (n lo hi : Nat) (h : IsNode n lo hi) : IsPow2 (hi - lo) ∨ hi = n := by
  induction h with
  | root _ => exact Or.inr rfl
  | @left lo hi _ h1 _ =>
    left; rw [Nat.add_sub_cancel_left]; exact isPow2_largestPow2Lt _
  | @right lo hi _ h1 ih =>
    rcases ih with ⟨a, ha⟩ | ih
    · left
      have h2 : 2 ≤ hi - lo := h1
      have ha1 : 1 ≤ a := by
        apply Classical.byContradiction; intro hc
        have : a = 0 := by omega
        subst this; simp at ha; omega
      have hk : largestPow2Lt (hi - lo) = 2 ^ (a - 1) := by
        rw [ha]
        apply largestPow2Lt_eq_of
        · exact two_pow_lt_two_pow_iff.2 (by omega)
        · rw [← two_pow_succ', Nat.sub_add_cancel ha1]; exact Nat.le_refl _
      refine ⟨a - 1, ?_⟩
      rw [hk]
      have : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← two_pow_succ', Nat.sub_add_cancel ha1]
      omega
    · exact Or.inr ih

theorem isNode_of_shape (n : Nat) : ∀ (M y : Nat), IsNode n y (y + M) →
    ∀ (lo hi : Nat), y ≤ lo → hi ≤ y + M → lo < hi → Valid lo hi →
      (IsPow2 (hi - lo) ∨ hi = n) → IsNode n lo hi := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
  intro y hY lo hi hylo hhi hlt hv hshape
  by_cases hw : lo = y ∧ hi = y + M
  · obtain ⟨rfl, rfl⟩ := hw; exact hY
  have hM2 : 2 ≤ M := by
    apply Classical.byContradiction; intro hc; apply hw; omega
  have hb := largestPow2Lt_bounds hM2
  have hpos := largestPow2Lt_pos M
  have hsz : y + M - y = M := by omega
  have hYv := (isNode_valid' n y (y + M) hY).1.2
  rw [hsz] at hYv
  have hL : IsNode n y (y + largestPow2Lt M) := by
    have := IsNode.left hY (by omega); rwa [hsz] at this
  have hR : IsNode n (y + largestPow2Lt M) (y + largestPow2Lt M + (M - largestPow2Lt M)) := by
    have := IsNode.right hY (by omega)
    rw [hsz] at this
    rwa [show y + largestPow2Lt M + (M - largestPow2Lt M) = y + M by omega]
  by_cases h1 : hi ≤ y + largestPow2Lt M
  · exact ih _ hb.1 y hL lo hi hylo h1 hlt hv hshape
  by_cases h2 : y + largestPow2Lt M ≤ lo
  · exact ih (M - largestPow2Lt M) (by omega) _ hR lo hi h2 (by omega) hlt hv hshape
  -- `[lo, hi)` straddles the split, so it starts at `y` and is neither full nor at the edge.
  exfalso
  have hdy : bitCeil (hi - lo) ∣ y := by
    refine Nat.dvd_trans ?_ hYv
    rw [bitCeil_eq_two_pow M]
    exact bitCeil_dvd_two_pow (by have := le_two_pow_clog2 M; omega)
  have hd : bitCeil (hi - y - (lo - y)) ∣ lo - y := by
    rw [show hi - y - (lo - y) = hi - lo by omega]; exact Nat.dvd_sub hv.2 hdy
  have hk := largestPow2Lt_eq hM2
  rw [hk] at h1 h2 hb
  have hly := straddle_lo_eq_zero (j := clog2 M - 1) hd (by omega) (by omega)
  have hlo : lo = y := by omega
  subst hlo
  have hlt' : hi < lo + M := by
    apply Classical.byContradiction; intro hc; apply hw; omega
  rcases hshape with hp | hp
  · exact not_isPow2_between (j := clog2 M - 1) (by omega) (by omega) hp
  · have := (isNode_valid' n lo (lo + M) hY).2.2; omega

theorem isNode_iff' (n lo hi : Nat) (hv : Valid lo hi) (hlt : lo < hi) (hn : hi ≤ n) :
    IsNode n lo hi ↔ (IsPow2 (hi - lo) ∨ hi = n) := by
  constructor
  · exact isNode_shape n lo hi
  · intro hshape
    have hroot : IsNode n 0 (0 + n) := by rw [Nat.zero_add]; exact IsNode.root (by omega)
    exact isNode_of_shape n n 0 hroot lo hi (Nat.zero_le _) (by omega) hlt hv hshape

theorem isNode_fringe' (n lo hi : Nat) (hv : Valid lo hi) (hlt : lo < hi) (hn : hi ≤ n) :
    IsNode n lo (min (lo + bitCeil (hi - lo)) n) := by
  have hb := bitCeil_pos (hi - lo)
  have hv2 := hv.2
  rw [bitCeil_eq_two_pow] at hb hv2 ⊢
  apply (isNode_iff' n lo _ ⟨by omega, ?_⟩ (by omega) (by omega)).2
  · by_cases h : lo + 2 ^ clog2 (hi - lo) ≤ n
    · left; rw [Nat.min_eq_left h, Nat.add_sub_cancel_left]; exact ⟨_, rfl⟩
    · right; exact Nat.min_eq_right (by omega)
  · exact Nat.dvd_trans (bitCeil_dvd_two_pow (by omega)) hv2

end Tlog
