module

public import Pascal.Contact.Count
import Mathlib.Tactic.Linarith

/-!
# Contact with one fixed width

Use a variable for the second positive slot multiplied by a prescribed
polynomial in the first base. At each mark it can be expressed through
a determinant of order 2p. This doubles the contribution of that slot
to the local order.
-/

@[expose] public section

namespace Singmaster.FixedWide

open Singmaster.Contact Fintype

def u (i : Fin 200) : ℕ := 199-i.val
def d (i : Fin 200) : ℕ := (746-3*u i)/2
def r (i : Fin 200) : ℕ := 400-2*u i

theorem u_lt (i : Fin 200) : u i < 200 := by unfold u; omega
theorem u_inj : Function.Injective u := by
  intro i j h
  apply Fin.ext
  unfold u at h
  omega

theorem all_u {s : ℕ} (hs : s < 200) : ∃ i, u i = s :=
  ⟨⟨199-s,by omega⟩, by simp only [u]; omega⟩

abbrev Input (p h k : ℕ) :=
  Σ i : Fin 200, Tri (d i) × Fin (h*p) × Fin (k*p) × Fin 3200

abbrev Output (p : ℕ) :=
  Σ i : Fin 200, Tri (r i*p) × Fin 3400

private theorem progression (a b c n : ℕ) :
    6 * (∑ i ∈ Finset.range n, (a*i^2+b*i+c)) + 3*a*n^2 + 3*b*n =
      2*a*n^3+a*n+3*b*n^2+6*c*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih]


private theorem sum_gap :
    (∑ i : Fin 200, 3400*4*(3+2*i.val)*(2+2*i.val)) <
    (∑ i : Fin 200, 3200*(150+3*i.val)*(148+3*i.val)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 3400*4*(3+2*i)*(2+2*i)),
    Fin.sum_univ_eq_sum_range (fun i => 3200*(150+3*i)*(148+3*i))]
  have h₁ (i : ℕ) : 3400*4*(3+2*i)*(2+2*i) = 54400*i^2 + 136000*i + 81600 := by ring
  have h₂ (i : ℕ) : 3200*(150+3*i)*(148+3*i) = 28800*i^2 + 2860800*i + 71040000 := by ring
  simp only [h₁, h₂]
  have ha := progression 54400 136000 81600 200
  have hb := progression 28800 2860800 71040000 200
  omega

theorem slots {p h k : ℕ} (hp : 0 < p) (hh : 0 < h) (hk : 0 < k) :
    card (Marks h k) * card (Output p) < card (Input p h k) := by
  unfold Input Output Marks
  rw [card_sigma, card_sigma]
  simp only [card_prod, card_fin]
  apply Nat.lt_of_mul_lt_mul_left (a := 8)
  simp only [Finset.mul_sum]
  have hpos : 0 < h*k*p^2 := by positivity
  calc
    _ ≤ (∑ i : Fin 200, 3400*4*(3+2*i.val)*(2+2*i.val)) * (h*k*p^2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = 3400*4*(2 * card (Tri (r i*p))) * (h*k) := by ring
        _ ≤ 3400*4*(((3+2*i.val)*p)*((2+2*i.val)*p)) * (h*k) := by
          rw [twice_card_tri]
          have hr : r i = 2+2*i.val := by unfold r u; omega
          rw [hr]
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_right
          simp only [Nat.add_mul]
          omega
        _ = _ := by ring
    _ < (∑ i : Fin 200, 3200*(150+3*i.val)*(148+3*i.val)) * (h*k*p^2) :=
      Nat.mul_lt_mul_of_pos_right sum_gap hpos
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = 3200*((150+3*i.val)*(148+3*i.val)) * (h*k*p^2) := by ring
        _ ≤ 3200*((2*d i+2)*(2*d i)) * (h*k*p^2) := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_left
          unfold d u
          exact Nat.mul_le_mul (by omega) (by omega)
        _ = 3200*(4*(2*card (Tri (d i)))) * (h*k*p^2) := by
          rw [twice_card_tri]
          ring
        _ = _ := by ring

end Singmaster.FixedWide
