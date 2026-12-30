module

public import Pascal.Hermite.Columns

/-!
# Pivots from the smaller packet

A scalar selector prescribes the jet at one of the retained nodes.
Multiplication by the vector polynomial from the smaller aperture
preserves membership in the larger packet at both ends of the line.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Hermite

open Singmaster.Products Singmaster.Transport Polynomial
open Singmaster.Packet hiding action sample

variable {k ν m p D N A A' : ℕ}

/-- Scalar Hermite data can isolate any coordinate on the retained
rectangle, with arbitrary later Taylor coefficients. -/
theorem exists_selector {K : Type*} [Field K] [CharP K p] (hkp : k ≤ p)
    (i : Index k ν) :
    ∃ f : K[X], f.natDegree < k*ν ∧
      ∀ (j : Index k ν), j.2.val ≤ i.2.val → ∀ u : K[X],
        sample 0 j (f*u) = if j = i then u.eval (i.1.val : K) else 0 := by
  let : Nonempty (Fin k) := ⟨i.1⟩
  let r : Fin k → K[X] := fun a => if a = i.1 then X^i.2.val else 0
  have hinj : Function.Injective (fun a : Fin k => (a.val : K)) :=
    fun a b he => Fin.ext (natCast_injective_below _ hkp _ a.isLt _ b.isLt he)
  obtain ⟨f,hf,he⟩ := exists_taylor hinj (ν-1) r
  rw [Fintype.card_fin, Nat.sub_add_cancel (by have := i.2.isLt; omega)] at hf
  refine ⟨f,hf,?_⟩
  intro j hj u
  have ht : X^ν ∣ translate (j.1.val : K) f - r j.1 := by
    apply X_pow_dvd_iff.mpr
    intro d hd
    rw [coeff_sub, he _ _ (Nat.le_sub_one_of_lt hd), sub_self]
  have hx := X_pow_dvd_iff.mp
    (dvd_mul_of_dvd_left ht (translate (j.1.val : K) u)) j.2.val j.2.isLt
  rw [sub_mul, coeff_sub, sub_eq_zero] at hx
  rw [sample, add_zero, map_mul, hx]
  unfold r
  by_cases h₁ : j.1 = i.1
  · rw [ite_eq_left h₁, coeff_X_pow_mul']
    by_cases h₂ : j.2 = i.2
    · rw [h₂, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero,
        translate_apply, eval_comp, h₁, ite_eq_left (Prod.ext h₁ h₂)]
      simp
    · rw [ite_eq_right (fun h => h₂ (Fin.ext (le_antisymm hj h))),
        ite_eq_right (fun h => h₂ (congrArg Prod.snd h))]
  · rw [ite_eq_right h₁, zero_mul, coeff_zero, ite_eq_right (fun h => h₁ (congrArg Prod.fst h))]

variable [Fact p.Prime]

/-- Observe the first k nodes and the coordinates of the smaller packet. -/
def retained (p N : ℕ) [Fact p.Prime] (ν : ℕ) (hk : k ≤ m) (hA : A' ≤ A) :
    (Index m ν → Allowed p N A → ZMod p) →ₗ[ZMod p]
      (Index k ν → Allowed p N A' → ZMod p) where
  toFun x i a := x (Fin.castLE hk i.1, i.2) (Packet.expand hA a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem curve (g : Mask) (b : Bool) (hA : A'+ν*p ≤ A)
    (i : Index k ν) (u : Allowed p (D*p) A' → ZMod p) :
    ∃ w : Ambient p (D*p) → (ZMod p)[X],
      (∀ j, (w j).natDegree ≤ D) ∧ Travels A ν g b w ∧
      ∀ a : Allowed p (D*p) A', (w a.val).eval (i.1.val : ZMod p) = u a := by
  let l := g * Mask.axis b (i.1.val : ℤ)
  let r := reduceMask p (ZMod p) l
  obtain ⟨w,hd,he,hw⟩ := mask_line (D := D) g b (i.1.val : ℤ) (fullSection_mem r u)
  refine ⟨w, hd, ?_, ?_⟩
  · intro s d h
    exact packet_mono _
      ((Nat.add_le_add_left (Nat.mul_le_mul_right p (show d+1 ≤ ν from h)) _).trans hA) (hw s d)
  · intro a
    have hv := he a.val
    rw [Int.cast_natCast] at hv
    exact hv.trans (congrFun (fullProject_section r u) a)

/-- One map records all integer shifts. Its kernel is common to the
entire family of elementary translations on the same mask line. -/
def allShifts (p D A m ν : ℕ) [Fact p.Prime] (g : Mask) (b : Bool) :
    (Index m ν → Allowed p (D*p) A → ZMod p) →ₗ[ZMod p]
      (ℤ → Index m ν → Ambient p (D*p) → ZMod p) :=
  LinearMap.pi fun t => discrepancy (maskSection p (D*p) A) (lineList m ν g b 0)
    (lineList m ν g b t) (num m ν t)

theorem all_pivots (g : Mask) (b : Bool) (hk : k ≤ m) (hp : m ≤ p)
    (hd : k*ν + D ≤ m*ν) (hA : A'+ν*p ≤ A) :
    Pivots (allShifts p D A m ν g b)
      (retained p (D*p) ν hk ((Nat.le_add_right _ _).trans hA)) := by
  intro i u
  obtain ⟨w,hw,ht,he⟩ := curve g b hA i u
  obtain ⟨f,hf,hf'⟩ := exists_selector (K := ZMod p) (hk.trans hp) i
  have hs (a) : (f*w a).natDegree < m*ν :=
    natDegree_mul_le.trans_lt ((Nat.add_lt_add_of_lt_of_le hf (hw a)).trans_le hd)
  refine ⟨_,funext (fun t => (ht.times f).kernel hp hs t),?_⟩
  intro j hj
  funext a
  change sample (↑(0 : ℤ) : ZMod p) j (f * w a.val) = _
  rw [Int.cast_zero, hf' j hj, he]
  split <;> rfl

theorem line_pivots (g : Mask) (b : Bool) (t : ℤ) (hk : k ≤ m) (hp : m ≤ p)
    (hd : k*ν + D ≤ m*ν) (hA : A'+ν*p ≤ A) :
    Pivots (discrepancy (maskSection p (D*p) A) (lineList m ν g b 0)
      (lineList m ν g b t) (num m ν t))
      (retained p (D*p) ν hk ((Nat.le_add_right _ _).trans hA)) := by
  intro i u
  obtain ⟨x,hx,hr⟩ := all_pivots g b hk hp hd hA i u
  exact ⟨x,congrFun hx t,hr⟩

end Singmaster.Hermite
