module

public import Pascal.Numeric.Window
public import Pascal.Numeric.Nearby
public import Pascal.Inputs

/-!
# Interior counts from a power gap

A cutoff on the lower index gives an explicit bound for every value. A
cutoff on the value itself then excludes all the small lower indices and
leaves at most two representations in the prescribed interior.
-/

@[expose] public section

namespace Singmaster.Numeric

variable {C X t : ℕ}

theorem Nearby.pairGap_of_power
    (h : ∀ {N M n m : ℕ}, Left t N M → Left t n m →
      X ≤ M → M < m → N ≤ M^C → n ≤ m^C → (N-n+(m-M))^50 < M)
    (hx : 9 ≤ X) : Nearby.PairGap t C X := by
  intro n m N M h₁ h₂ h₃ h₄ h₅ h₆
  let r := N-n+(m-M)
  change 8*r^3 < M
  rcases le_or_gt r 1 with hr | hr
  · have : r^3 ≤ 1 := by simpa using Nat.pow_le_pow_left hr 3
    omega
  · apply lt_of_le_of_lt _ (show r^50 < M from h h₁ h₂ h₃ h₄ h₅ h₆)
    calc
      _ ≤ r^3*r^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ r) 3)
      _ = r^6 := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

variable (h : ∀ {C t N M n m : ℕ}, 0 < C → Left t N M → Left t n m →
  2^(2^(5000000*C)) ≤ M → M < m → N ≤ M^C → n ≤ m^C → (N-n+(m-M))^50 < M)

include h

theorem interior_pair_gap (hc : 0 < C) : Nearby.PairGap t C (2^(2^(5000000*C))) := by
  have he : 2^2 ≤ (2:ℕ)^(5000000*C) := Nat.pow_le_pow_right (by decide) (by omega)
  have hx : 9 ≤ (2:ℕ)^(2^(5000000*C)) :=
    (show 9 ≤ (2:ℕ)^(2^2) by decide).trans (Nat.pow_le_pow_right (by decide) he)
  exact fun {n m N M} h₁ h₂ =>
    Nearby.pairGap_of_power (t := t) (C := C) (h hc) hx h₁ h₂

/-- A numerical count with no lower bound on the value. -/
theorem interior_card_le (hc : 0 < C) :
    ((leftPairs t).filter fun p => p.1 ≤ p.2^C).card ≤ 2^(2^(5000000*C))+2 :=
  Nearby.interior (interior_pair_gap h hc)

/-- Above the indicated threshold even the smallest admissible lower
index lies in the range of the power gap. -/
theorem interior_two (C : ℕ) (ht : 2^((2^(2^(5000000*(C+1))))^(C+1)) ≤ t) :
    ((leftPairs t).filter fun p => p.1 ≤ p.2^C).card ≤ 2 := by
  let X : ℕ := 2^(2^(5000000*(C+1)))
  apply Nearby.count_two (interior_pair_gap (t := t) h (Nat.succ_pos C))
  intro n m hp
  obtain ⟨hl,hn⟩ := Finset.mem_filter.mp hp
  have hf : Left t n m := mem_leftPairs.mp hl
  have hu : n ≤ m^(C+1) :=
    (show n ≤ m^C from hn).trans (Nat.pow_le_pow_right hf.1.1 (Nat.le_succ C))
  refine ⟨hf,?_,hu⟩
  change X ≤ m
  by_contra! hm
  have hrow : n ≤ X^(C+1) := hu.trans (Nat.pow_le_pow_left hm.le _)
  have ht' : t < 2^(X^(C+1)) := by
    rw [← hf.1.2.2]
    exact (Nat.choose_lt_two_pow n m (hf.1.1.trans hf.1.2.1)).trans_le
      (Nat.pow_le_pow_right (by decide) hrow)
  exact ht'.not_ge ht

theorem interior_bound : InteriorBound :=
  fun C => ⟨2^((2^(2^(5000000*(C+1))))^(C+1)), fun _ ht => interior_two h C ht⟩

end Singmaster.Numeric
