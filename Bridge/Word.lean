module

public import Bridge.Stack

/-!
# The word with one distinguished position

Only the middle site reads the position at first. Two more readers appear
in the ideal output. Each helper word is a local selection of one power
of an enlarged stack.
-/

@[expose] public section
open ArithmeticProofFramework Finset
noncomputable section
namespace Singmaster.Arithmetic

variable {V I R : Type} {X : V → Type} {m : ℕ}

def pad (I : Type) (T : Arr X R) : Arr (fun v => X v × I) R :=
  fun z => T fun v => (z v).1

abbrev Slots (m : ℕ) (X : V → Type) := fun v => Fin m → X v

abbrev Tagged (m : ℕ) (X : V → Type) := fun v => (Fin m → X v) × Fin m

def pattern [CommMonoid R] (C U : Arr X R) (i : Fin m) : Arr (Slots m X) R :=
  fun z => ∏ j, (if j = i then C else U) (fun v => z v j)

def marked [CommMonoid R] (m : ℕ) (u : V) (C U : Arr X R) : Arr (Tagged m X) R :=
  stack u (pattern C U)

def ideal [CommSemiring R] (m : ℕ) (S : Finset V) (C U : Arr X R) : Arr (Tagged m X) R :=
  blocks S (pattern C U)

theorem pattern_ne [CommMonoidWithZero R] [Nontrivial R] [NoZeroDivisors R] {C U : Arr X R} (hc : C ≠ 0) (hu : U ≠ 0)
    (i : Fin m) : pattern C U i ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hc
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hu
  refine Function.ne_iff.mpr ⟨fun v j => if j = i then x v else y v, ?_⟩
  apply prod_ne_zero_iff.mpr
  intro j _
  by_cases h : j = i
  · simpa [h] using hx
  · simpa [h] using hy

theorem marked_ne [CommMonoidWithZero R] [Nontrivial R] [NoZeroDivisors R] {C U : Arr X R} (u : V) (hm : 0 < m)
    (hc : C ≠ 0) (hu : U ≠ 0) : marked m u C U ≠ 0 :=
  stack_ne u (pattern_ne hc hu ⟨0,hm⟩)

theorem ideal_ne [CommSemiring R] [Nontrivial R] [NoZeroDivisors R] {C U : Arr X R} {S : Finset V} (hs : S.Nonempty)
    (hm : 0 < m) (hc : C ≠ 0) (hu : U ≠ 0) : ideal m S C U ≠ 0 :=
  blocks_ne hs (pattern_ne hc hu ⟨0,hm⟩)

theorem pad_ne [Zero R] [Nonempty I] {C : Arr X R} (hc : C ≠ 0) : pad I C ≠ 0 := by
  intro h
  exact hc (funext fun z => congrFun h (fun v => (z v,Classical.arbitrary I)))

theorem pattern_split [CommMonoid R] (C U : Arr X R) (i : Fin m) (z : ∀ v, Fin m → X v) :
    pattern C U i z = C (fun v => z v i) * ∏ j ∈ univ.erase i, U (fun v => z v j) := by
  unfold pattern
  rw [← mul_prod_erase _ _ (mem_univ i), ite_eq_left (rfl : i = i)]
  exact congrArg (_ * ·) (prod_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1])

@[simp] theorem reduce_pattern (p : ℕ) (C U : Arr X ℤ) (i : Fin m) :
    reduce p (pattern C U i) = pattern (reduce p C) (reduce p U) i := by
  funext z
  simp [reduce,pattern_split]

@[simp] theorem reduce_marked (p m : ℕ) (u : V) (C U : Arr X ℤ) :
    reduce p (marked m u C U) = marked m u (reduce p C) (reduce p U) := by
  simp [marked]

@[simp] theorem reduce_ideal (p m : ℕ) (S : Finset V) (C U : Arr X ℤ) :
    reduce p (ideal m S C U) = ideal m S (reduce p C) (reduce p U) := by
  simp [ideal]

theorem pattern_mul [CommSemiring R] (c : R) (C U : Arr X R) (i : Fin m) :
    pattern (c • C) U i = c • pattern C U i := by
  funext z
  simp [pattern_split,mul_assoc]

theorem marked_mul [CommSemiring R] (c : R) (m : ℕ) (u : V) (C U : Arr X R) :
    marked m u (c • C) U = c • marked m u C U := by
  funext z
  simp [marked,stack,pattern_mul]

namespace Stage

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {s : Stage V} {C U : Arr X ℤ}

theorem cost_pad (s : Stage V) (I : Type) [Fintype I] [Nonempty I] (C : Arr X ℤ) :
    s.cost (pad I C) = s.cost C :=
  le_antisymm (s.cost_select (fun v (x : X v × I) => x.1) C)
    (s.cost_select (fun v (x : X v) => (x,Classical.arbitrary I)) (pad I C))

theorem cost_pattern (s : Stage V) (hc : C ≠ 0) (hu : U ≠ 0) (i : Fin m) :
    s.cost (pattern C U i) = s.cost C + (m-1 : ℕ) * s.cost U := by
  let A (j : Fin m) := if j = i then extend C else extend U
  have h (j : Fin m) : A j ≠ 0 := by
    unfold A
    split <;> simpa
  have he : extend (pattern C U i) = integralInProof (X := fun _ => X) A := by
    funext z
    unfold extend pattern integralInProof
    rw [Int.cast_prod]
    exact prod_congr rfl fun j _ => by unfold A; split <;> rfl
  rw [← value_extend, he, value, s.C.F.toTensorValuation.integralInProof _ h,
    ← add_sum_erase _ _ (mem_univ i)]
  simp only [A, ite_eq_left (rfl : i = i)]
  change s.cost C + (∑ j ∈ univ.erase i, s.value (A j)) = _
  congr 1
  calc
    _ = ∑ _j ∈ univ.erase i, s.cost U := sum_congr rfl fun j hj => by
      rw [show A j = extend U from ite_eq_right (mem_erase.mp hj).1, value_extend]
    _ = _ := by simp [card_erase_of_mem, nsmul_eq_mul]

theorem cost_ideal (s : Stage V) {S : Finset V} (hs : S.Nonempty) (hm : 0 < m)
    (hc : C ≠ 0) (hu : U ≠ 0) :
    s.cost C + (m-1 : ℕ) * s.cost U + Flat.Vleft (fun v : S => s.y v) * Real.log m ≤
      s.cost (ideal m S C U) := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have h := cost_blocks (s := s) (a := s.cost C + (m-1 : ℕ) * s.cost U) hs
    (pattern C U) (fun i : Fin m => ⟨pattern_ne hc hu i, (s.cost_pattern hc hu i).ge⟩)
  rw [Fintype.card_fin] at h
  exact h

theorem helper_marked [DecidableEq I] (s : Stage V) (u : V) (A : I → Arr X ℤ)
    (J : Finset I) (i : I) (m : ℕ) :
    s.cost (marked m u (pad J (A i)) (stacked u A J)) ≤ m * s.cost (stacked u A (insert i J)) := by
  let f (v : V) (z : Tagged m (fun w => X w × J) v) (j : Fin m) :
      X v × (insert i J : Finset I) :=
    ((z.1 j).1, if j = z.2 then ⟨i,mem_insert_self i J⟩
      else ⟨(z.1 j).2,mem_insert_of_mem (z.1 j).2.property⟩)
  rw [← cost_power]
  apply le_trans _ (s.cost_select f (power m (stacked u A (insert i J))))
  apply le_of_eq
  congr 1
  funext z
  unfold marked pattern stack power
  apply prod_congr rfl
  intro j _
  by_cases he : j = (z u).2 <;> simp [stacked,stack,pad,f,he]

end Stage
end Singmaster.Arithmetic
