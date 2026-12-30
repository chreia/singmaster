module

public import Pascal.Taylor.Dual

/-!
# Summing the dual bounds

Only the pairs within distance Y/Q are charged at the full box size.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Taylor

open Singmaster.Numeric Singmaster.Vinogradov Finset Real

variable {k s H : ℕ} {S : Finset ℕ} {γ : ℕ → ℂ} {Y Q : ℝ}

def Spaced (i : Fin k) (H : ℕ) (Y Q : ℝ) (S : Finset ℕ) (α : ℕ → Fin k → ℝ) : Prop :=
  ∀ n ∈ S, ∀ m ∈ S, Y/Q < |(n:ℝ)-m| →
    |α n i - α m i| ≤ 1/2 ∧ Q ≤ (H:ℝ)^(i.val+1) * |α n i - α m i|

theorem near_count (S : Finset ℕ) (n : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    ((S.filter fun m : ℕ => |(n:ℝ)-m| ≤ L).card : ℝ) ≤ 3*L := by
  have hs : (S.filter fun m : ℕ => |(n:ℝ)-m| ≤ L) ⊆ Icc (n-⌊L⌋₊) (n+⌊L⌋₊) := by
    intro m hm
    have hh := abs_le.mp (mem_filter.mp hm).2
    apply mem_Icc.mpr
    rcases le_total m n with h|h
    · have ht : n-m ≤ ⌊L⌋₊ := Nat.le_floor (by rw [Nat.cast_sub h]; exact hh.2)
      omega
    · have ht : m-n ≤ ⌊L⌋₊ := Nat.le_floor (by rw [Nat.cast_sub h]; linarith)
      omega
  have ht := card_le_card hs
  rw [Nat.card_Icc] at ht
  have hc : ((S.filter fun m : ℕ => |(n:ℝ)-m| ≤ L).card : ℝ) ≤ 2*(⌊L⌋₊:ℝ)+1 := by
    exact_mod_cast (show (S.filter fun m : ℕ => |(n:ℝ)-m| ≤ L).card ≤ 2*⌊L⌋₊+1 by omega)
  linarith [Nat.floor_le (show 0 ≤ L by linarith)]

theorem dual_bound {α : ℕ → Fin k → ℝ} {i : Fin k} (s : ℕ)
    (hq : 0 < Q) (hQ : Q ≤ Y) (hcard : (S.card:ℝ) ≤ 5*Y)
    (hγ : ∀ n, ‖γ n‖ = 1) (h : Spaced i H Y Q S α) :
    ∑ y ∈ box k s H, ‖dual S α γ y‖^2 ≤ 40 * Y^2 * (box k s H).card / Q := by
  have hy := hq.trans_le hQ
  let M : ℝ := (box k s H).card
  have hm : 0 ≤ M := Nat.cast_nonneg _
  have h1 : 1 ≤ Y/Q := (one_le_div hq).mpr hQ
  have row (n) (hn : n ∈ S) :
      ∑ m ∈ S, ‖kernel s H (α n) (α m)‖ ≤ 8 * Y * M / Q := by
    calc
      _ ≤ ∑ m ∈ S, ((if |(n:ℝ)-m| ≤ Y/Q then M else 0) + M/Q) := by
        refine sum_le_sum fun m hm' => ?_
        split
        · exact (kernel_trivial _ _ _ _).trans (le_add_of_nonneg_right (by positivity))
        · rw [zero_add]
          obtain ⟨hu,hl⟩ := h n hn m hm' (by linarith)
          exact kernel_gain s H _ _ i hq hu hl
      _ ≤ 3*(Y/Q)*M+(5*Y)*(M/Q) := by
        rw [sum_add_distrib, ← sum_filter, sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (near_count S n h1) hm)
          (mul_le_mul_of_nonneg_right hcard (by positivity))
      _ = _ := by ring
  refine (dual_le _ _ hγ _ _).trans ((sum_le_sum row).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 8*Y*M/Q)).trans_eq
    (by unfold M; ring)

theorem short_power {α : ℕ → Fin k → ℝ} {i : Fin k}
    (hH : 0 < H) (hs : 1 ≤ s)
    (hq : 0 < Q) (hQ : Q ≤ Y) (hcard : (S.card:ℝ) ≤ 5*Y)
    (h : Spaced i H Y Q S α) :
    (∑ n ∈ S, ‖short H (α n)‖)^(2*s) ≤
      100^(2*s) * Y^(2*s) * ((s:ℝ)+1)^k * ((J k s H : ℝ)*(H:ℝ)^K k) / Q := by
  obtain ⟨γ,hγ,hc⟩ := moment_bound S α hH hs
  have hd := dual_bound s hq hQ hcard hγ h
  rw [box_card] at hd
  push_cast at hd
  have hy := hq.trans_le hQ
  refine hc.trans ((mul_le_mul (pow_le_pow_left₀ (by positivity) hcard (2*(s-1)))
    (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ J k s H)) (by positivity)
    (by positivity)).trans ?_)
  have hc' : (5:ℝ)^(2*(s-1)) * 40 ≤ 100^(2*s) := by
    calc
      _ ≤ (100:ℝ)^(2*(s-1)) * 100^2 := by gcongr <;> norm_num
      _ = _ := by rw [← pow_add,show 2*(s-1)+2 = 2*s by omega]
  rw [mul_pow]
  calc
    _ = ((5:ℝ)^(2*(s-1)) * 40) * (Y^(2*(s-1))*Y^2) *
        ((s:ℝ)+1)^k * ((J k s H : ℝ)*(H:ℝ)^K k) / Q := by ring
    _ ≤ _ := by
      rw [← pow_add,show 2*(s-1)+2 = 2*s by omega]
      gcongr

end Singmaster.Taylor
