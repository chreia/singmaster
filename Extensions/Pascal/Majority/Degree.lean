module

public import Pascal.Majority.Basic

/-!
# Degree bounds for the threshold test

An integral weight cutoff is one filtration. A degree in a single channel
is another. Using a separate base cost for each block handles both.
-/

@[expose] public section

namespace Singmaster.Majority

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- The only properties needed of an upper bound on the degree. -/
structure Filtration (R : Type*) [CommRing R] where
  bound : ℕ → R → Prop
  one : bound 0 1
  mono : ∀ {a b : ℕ} {f : R}, bound a f → a ≤ b → bound b f
  plus : ∀ {a : ℕ} {f g : R}, bound a f → bound a g → bound a (f + g)
  minus : ∀ {a : ℕ} {f g : R}, bound a f → bound a g → bound a (f - g)
  times : ∀ {a b : ℕ} {f g : R}, bound a f → bound b g → bound (a + b) (f * g)

namespace Filtration

variable (F : Filtration R)
variable {U : Finset ι} {A B : ι → R} {a : ι → ℕ} {b c : ℕ}

theorem zero (b : ℕ) : F.bound b 0 :=
  F.mono (by simpa using F.minus F.one F.one : F.bound 0 0) (Nat.zero_le _)

omit [DecidableEq ι] in
theorem sum (h : ∀ i ∈ U, F.bound b (A i)) : F.bound b (∑ i ∈ U, A i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using F.zero b
  | @insert i U hi ih =>
    rw [Finset.sum_insert hi]
    exact F.plus (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [DecidableEq ι] in
theorem prod (h : ∀ i ∈ U, F.bound (a i) (A i)) :
    F.bound (∑ i ∈ U, a i) (∏ i ∈ U, A i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using F.one
  | @insert i U hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact F.times (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem factor_bound (S : Finset ι) (i : ι) (h : F.bound b (A i)) :
    F.bound b (factor S A i) := by
  unfold factor
  split
  · exact h
  · exact F.minus (F.mono F.one (Nat.zero_le _)) h

/-- Allow a different base cost in every block. The increments can only cost
extra in the blocks carrying a retained difference. -/
theorem trunc_bound (k : ℕ)
    (hA : ∀ i ∈ U, F.bound (a i) (A i))
    (hB : ∀ i ∈ U, F.bound (a i + c) (B i)) :
    F.bound ((∑ i ∈ U, a i) + k * c) (trunc U k A B) := by
  apply F.sum
  intro I hI
  obtain ⟨hI, hcard⟩ := Finset.mem_filter.mp hI
  have hs := Finset.mem_powerset.mp hI
  have h₁ : F.bound (∑ i ∈ I, (a i + c)) (∏ i ∈ I, (B - A) i) :=
    F.prod fun i hi =>
      F.minus (hB i (hs hi)) (F.mono (hA i (hs hi)) (Nat.le_add_right _ _))
  have h₂ : F.bound (∑ i ∈ U \ I, a i) (∏ i ∈ U \ I, A i) :=
    F.prod fun i hi => hA i (Finset.mem_sdiff.mp hi).1
  refine F.mono (F.times h₁ h₂) ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, add_comm,
    ← add_assoc, Finset.sum_sdiff hs]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right c hcard) _

theorem high_bound (k : ℕ) (hB : ∀ i ∈ U, F.bound (a i) (B i)) :
    F.bound (∑ i ∈ U, a i) (high U k B) := by
  apply F.sum
  intro S _
  exact F.prod fun i hi => F.factor_bound S i (hB i hi)

theorem low_bound (k : ℕ)
    (hA : ∀ i ∈ U, F.bound (a i) (A i))
    (hB : ∀ i ∈ U, F.bound (a i + c) (B i)) :
    F.bound ((∑ i ∈ U, a i) + k * c) (low U k A B) := by
  apply F.sum
  intro S _
  exact F.trunc_bound k (fun i hi => F.factor_bound S i (hA i hi))
    (fun i hi => F.factor_bound S i (hB i hi))

theorem high_uniform (k : ℕ) (hB : ∀ i ∈ U, F.bound b (B i)) :
    F.bound (U.card * b) (high U k B) := by
  simpa using F.high_bound (a := fun _ => b) k hB

theorem low_uniform (k : ℕ) (hA : ∀ i ∈ U, F.bound b (A i))
    (hB : ∀ i ∈ U, F.bound c (B i)) :
    F.bound (U.card * b + k * (c - b)) (low U k A B) := by
  have hB' : ∀ i ∈ U, F.bound (b + (c - b)) (B i) :=
    fun i hi => F.mono (hB i hi) (by omega)
  simpa using F.low_bound (a := fun _ => b) (c := c - b) k hA hB'

/-- A single channel belongs to just one block. The total cost in this
filtration does not depend on the number of exceptional blocks. -/
theorem one_block (j : ι) (k : ℕ)
    (hA : ∀ i ∈ U, F.bound (if i = j then b else 0) (A i))
    (hB : ∀ i ∈ U, F.bound (if i = j then b else 0) (B i)) :
    F.bound b (low U k A B) ∧ F.bound b (high U k B) := by
  let d (i : ι) := if i = j then b else 0
  have hsum : (∑ i ∈ U, d i) ≤ b := by
    simp only [d, Finset.sum_ite_eq']
    split <;> omega
  have hb : ∀ i ∈ U, F.bound (d i + 0) (B i) := hB
  refine ⟨F.mono (F.low_bound (a := d) (c := 0) k hA hb) ?_,
    F.mono (F.high_bound (a := d) k hB) hsum⟩
  simpa using hsum

end Filtration
end Singmaster.Majority
