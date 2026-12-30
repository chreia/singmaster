module

public import Schedule.TowerCover

/-!
# Counting common residues in translated intervals
-/

@[expose] public section

namespace Singmaster.Overlap

open Finset

variable {D L i j n N q : ℕ}

def shared (D i j : ℕ) : ℕ := (Ico i (i+D) ∩ Ico j (j+D)).card

theorem shared_self (D i : ℕ) : shared D i i = D := by
  simp [shared, Nat.card_Ico]

theorem shared_swap (D i j : ℕ) : shared D i j = shared D j i := by
  rw [shared, shared, inter_comm]

def occupied (D i z : ℕ) := if z ∈ Ico i (i+D) then 1 else 0

private theorem inRange (hi : i+D ≤ L) : Ico i (i+D) ⊆ range L :=
  fun _ h => mem_range.mpr ((mem_Ico.mp h).2.trans_le hi)

theorem mass (hi : i+D ≤ L) : ∑ z ∈ range L, occupied D i z = D := by
  unfold occupied
  rw [sum_ite_mem, inter_eq_right.mpr (inRange hi)]
  simp [Nat.card_Ico]

theorem paired_mass (hi : i+D ≤ L) :
    ∑ z ∈ range L, occupied D i z * occupied D j z = shared D i j := by
  have h (z) : occupied D i z * occupied D j z =
      if z ∈ Ico i (i+D) ∩ Ico j (j+D) then 1 else 0 := by
    by_cases hz : z ∈ Ico i (i+D) <;> simp only [occupied, mem_inter, hz, ite_true,
      ite_false, false_and, true_and, one_mul, zero_mul]
  simp_rw [h]
  rw [sum_ite_mem, inter_eq_right.mpr (inter_subset_left.trans (inRange hi))]
  simp [shared]

theorem energy {α : Type*} {S : Finset α} {J : α → ℕ} (h : ∀ x ∈ S, J x + D ≤ L) :
    (S.card*D)^2 ≤ L * ∑ x ∈ S, ∑ y ∈ S, shared D (J x) (J y) := by
  let f := fun z => ∑ x ∈ S, occupied D (J x) z
  have mass₁ : ∑ z ∈ range L, f z = S.card*D := by
    unfold f
    rw [sum_comm]
    exact (sum_congr rfl (fun x hx => mass (h x hx))).trans (by simp)
  have mass₂ : ∑ z ∈ range L, f z ^ 2 =
      ∑ x ∈ S, ∑ y ∈ S, shared D (J x) (J y) := by
    unfold f
    simp_rw [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun x hx => ?_)
    rw [sum_comm]
    exact sum_congr rfl fun y _ => paired_mass (h x hx)
  have cs := sum_mul_sq_le_sq_mul_sq (range L) (fun _ => 1) f
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,card_range,mul_one,mass₁,mass₂] using cs

theorem shifted (_hi : i ≤ n) (hj : j ≤ N)
    (hn : N+D ≤ n) (h₁ : q ∣ n-i) (h₂ : q ∣ N-j) :
    q^(shared D i j) ∣ weight (n-N) D := by
  let S := (range D).filter fun u => i+u ∈ Ico j (j+D)
  have hS : shared D i j ≤ S.card := by
    apply card_le_card_of_injOn (fun z => z-i)
    · intro z hz
      obtain ⟨hi',hj'⟩ := mem_inter.mp hz
      have := mem_Ico.mp hi'
      exact mem_filter.mpr ⟨mem_range.mpr (show z-i < D by omega), by simpa only [Nat.add_sub_of_le this.1] using hj'⟩
    · intro z hz z' hz' he
      have := mem_Ico.mp (mem_inter.mp hz).1
      have := mem_Ico.mp (mem_inter.mp hz').1
      change z-i = z'-i at he
      omega
  let F (u) := atom (n-N+u) D
  have hF : q^S.card ∣ ∏ u ∈ S, F u := by
    rw [← prod_const]
    apply prod_dvd_prod_of_dvd
    intro u hu
    have hh := mem_Ico.mp (mem_filter.mp hu).2
    let v := i+u-j
    have hv : v < D := by unfold v; omega
    have he : n-N+u-v = (n-i)-(N-j) := by unfold v; omega
    apply dvd_trans _ (atom_dvd (by omega : D ≤ n-N+u) hv)
    rw [he]
    exact Nat.dvd_sub h₁ h₂
  apply (Nat.pow_dvd_pow q hS).trans
  exact hF.trans (prod_dvd_prod_of_subset S (range D) F (filter_subset _ _))

end Singmaster.Overlap
