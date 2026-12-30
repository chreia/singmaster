module

public import Pascal.Congruencing.Roots
public import Pascal.Congruencing.Digits
public import Mathlib.Data.Fintype.Perm

/-!
# Counting tuples with power sums at mixed precisions

Each possible choice of the upper digits fixes all k sums modulo p^k.
When coordinates are distinct modulo p, the fiber of that choice consists
of permutations of any one representative.
-/

@[expose] public section

namespace Singmaster.Vinogradov

open Finset

variable {p k N : ℕ} [Fact p.Prime]

theorem perm_of_shifted (hp : k < p) (ξ : ℕ) (y z : Fin k → ℕ)
    (hy : ∀ i, y i < p^k) (hz : ∀ i, z i < p^k)
    (hi : Function.Injective fun i => y i % p)
    (hs : ∀ j : Fin k,
      (∑ i, (y i+ξ)^(j.val+1)) ≡ (∑ i, (z i+ξ)^(j.val+1)) [MOD p^k]) :
    ∃ σ : Equiv.Perm (Fin k), y = z ∘ σ := by
  have hi' : Function.Injective fun i => (y i + ξ) % p := by
    intro i j hij
    exact hi (Nat.ModEq.add_right_cancel' ξ (show y i + ξ ≡ y j + ξ [MOD p] from hij))
  have hs' (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
      (∑ i, (y i+ξ)^j) ≡ (∑ i, (z i+ξ)^j) [MOD p^k] := by
    cases j with
    | zero => omega
    | succ j => exact hs ⟨j,hjk⟩
  obtain ⟨σ,hσ⟩ := perm_of_sums_nat hp (fun i => y i+ξ) (fun i => z i+ξ) hi' hs'
  exact ⟨σ, funext fun i =>
    (Nat.ModEq.add_right_cancel' ξ (hσ i)).eq_of_lt_of_lt (hy i) (hz (σ i))⟩

theorem tuples_bound_family (hp : k < p) (ξ : ℕ) (s : Finset (Fin k → ℕ))
    (ht : ∀ y ∈ s, ∀ i, y i < p^k)
    (hi : ∀ y ∈ s, Function.Injective fun i => y i % p)
    (hs : ∀ y ∈ s, ∀ z ∈ s, ∀ j : Fin k,
      (∑ i, (y i+ξ)^(j.val+1)) ≡ (∑ i, (z i+ξ)^(j.val+1)) [MOD p^(j.val+1)]) :
    s.card ≤ k.factorial * p^(k*k - (k*(k+1)/2)) := by
  let f := fun (y : Fin k → ℕ) (j : Fin k) => ∑ i, (y i + ξ)^(j.val+1)
  let u := fun (y : Fin k → ℕ) (j : Fin k) => upper p j (f y j)
  have hc : (s.image u).card ≤ p^(k*k - (k*(k+1)/2)) :=
    upper_image (Fact.out : p.Prime).pos s f
  refine le_trans (s.card_le_mul_card_image (f := u) k.factorial ?_)
    (Nat.mul_le_mul_left _ hc)
  intro b hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
  let orbit := (univ : Finset (Equiv.Perm (Fin k))).image (fun σ : Equiv.Perm (Fin k) => z ∘ σ)
  have hcard : orbit.card ≤ k.factorial := by
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_perm,Fintype.card_fin]
  apply le_trans _ hcard
  apply card_le_card
  intro y hy
  obtain ⟨hys,he⟩ := mem_filter.mp hy
  obtain ⟨σ,hσ⟩ := perm_of_shifted hp ξ y z (ht y hys) (ht z hz) (hi y hys)
    (fun j => complete j (hs y hys z hz j) (congrFun he j))
  exact mem_image.mpr ⟨σ,mem_univ _,hσ.symm⟩

theorem tuples_bound_factorial (hp : k < p) (hN : N ≤ p^k) (ξ : ℕ) (x : Fin k → ℕ) :
    ((Fintype.piFinset fun _ : Fin k => range N).filter (fun y =>
      (Function.Injective fun i => y i % p) ∧ ∀ j : Fin k,
        (∑ i, (x i+ξ)^(j.val+1)) ≡ (∑ i, (y i+ξ)^(j.val+1)) [MOD p^(j.val+1)])).card ≤
      k.factorial * p^(k*k - (k*(k+1)/2)) := by
  apply tuples_bound_family hp ξ
  · intro y hy i
    exact (mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hy).1 i)).trans_le hN
  · exact fun _ hy => (mem_filter.mp hy).2.1
  · intro y hy z hz j
    exact ((mem_filter.mp hy).2.2 j).symm.trans ((mem_filter.mp hz).2.2 j)

theorem tuples_bound (hp : k < p) (hN : N ≤ p^k) (ξ : ℕ) (x : Fin k → ℕ) :
    ((Fintype.piFinset fun _ : Fin k => range N).filter (fun y =>
      (Function.Injective fun i => y i % p) ∧ ∀ j : Fin k,
        (∑ i, (x i+ξ)^(j.val+1)) ≡ (∑ i, (y i+ξ)^(j.val+1)) [MOD p^(j.val+1)])).card ≤
      k^k * p^(k*k - (k*(k+1)/2)) :=
  (tuples_bound_factorial hp hN ξ x).trans
    (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _))

end Singmaster.Vinogradov
