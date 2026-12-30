module

public import Wide.FixedWide.Reduction
public import Wide.FixedWide.Substitution

/-!
# Degree under Witt-polynomial evaluation

A bound d on the lower coordinate and pd+c on the upper coordinate
is stable under sums. Under products the lower bounds add and the
same additional allowance c suffices regardless of the power.
-/

@[expose] public section

noncomputable section
namespace Singmaster.FixedWide

open Contact Graph Decoder Majority Polarization.Witt MvPolynomial

variable {R : Type} [CommRing R] {a p d e c : ℕ}

def WBound (F : Filtration R) (d c : ℕ) (u : W p R) : Prop :=
  F.bound d u.lo ∧ F.bound (p*d + c) u.hi

namespace WBound

variable {F : Filtration R} {u v : W p R}

theorem mono (h : WBound F d c u) (hd : d ≤ e) : WBound F e c u :=
  ⟨F.mono h.1 hd, F.mono h.2 (Nat.add_le_add_right (Nat.mul_le_mul_left p hd) _)⟩

theorem plus (h : WBound F d c u) (h' : WBound F d c v) :
    WBound F d c (u+v) := by
  refine ⟨F.plus h.1 h'.1, ?_⟩
  rw [W.add_hi]
  refine F.plus (F.plus h.2 h'.2) ?_
  rw [carry, ← zero_sub]
  refine F.minus (F.zero _) (F.sum fun i hi => ?_)
  have hip : i ≤ p := (Finset.mem_range.mp (Finset.mem_erase.mp hi).2).le
  refine F.mono (F.times (F.times (F.power h.1 i) (F.power h'.1 (p-i))) (F.nat _)) ?_
  rw [Nat.add_zero, ← Nat.add_mul, Nat.add_sub_of_le hip]
  exact Nat.le_add_right _ _

theorem times (h : WBound F d c u) (h' : WBound F e c v) :
    WBound F (d+e) c (u*v) := by
  refine ⟨F.times h.1 h'.1, ?_⟩
  rw [W.mul_hi, Nat.mul_add]
  refine F.plus (F.mono (F.times (F.power h.1 p) h'.2) (by omega))
    (F.mono (F.times (F.power h'.1 p) h.2) (by omega))

variable [Fact p.Prime] [CharP R p]

theorem power (h : WBound F d c u) (n : ℕ) : WBound F (n*d) c (u^n) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.zero_mul]
    exact ⟨F.one,F.zero _⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.times h

theorem total {ι : Type} {z : ι → W p R} (S : Finset ι)
    (h : ∀ i, WBound F d c (z i)) :
    WBound F d c (∑ i ∈ S, z i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨F.zero _,F.zero _⟩
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).plus ih

theorem numeral {z : Inputs a → W p R}
    (h : ∀ i, WBound F d c (z (.inl i))) (hr : WBound F e c (z (.inr 1))) :
    WBound F (d + a*e) c (combine z) :=
  total _ fun i => ((h i).times (hr.power i.val)).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)) _)

end WBound

variable (K : Type) [CommRing K] (p a M N L : ℕ) [Fact p.Prime] [CharP K p]

theorem ordinary_combined :
    WBound (weightFiltration K (ordinaryGrade a M N L)) (a * Products.weights4 M N L 1) 0
      (combine (coordinate p)) := by
  let F := weightFiltration K (ordinaryGrade a M N L)
  let z : Inputs a → W p (DigitPoly a K) := coordinate p
  have h (i : Fin (a+1)) : WBound F 0 0 (z (.inl i)) := by
    unfold WBound
    rw [Nat.mul_zero, Nat.zero_add]
    exact ⟨weighted_X K (ordinaryGrade a M N L) (.inl i,false),
      weighted_X K (ordinaryGrade a M N L) (.inl i,true)⟩
  have hr : WBound F (Products.weights4 M N L 1) 0 (z (.inr 1)) :=
    ⟨weighted_X K (ordinaryGrade a M N L) (.inr 1,false),
      F.mono (weighted_X K (ordinaryGrade a M N L) (.inr 1,true)) (Nat.zero_le _)⟩
  simpa only [Nat.zero_add] using WBound.numeral (z := z) h hr

theorem active_combined :
    WBound (weightFiltration K (activeGrade a p)) 1 p (combine (coordinate p)) := by
  let F := weightFiltration K (activeGrade a p)
  let z : Inputs a → W p (DigitPoly a K) := coordinate p
  have h (i : Fin (a+1)) : WBound F 1 p (z (.inl i)) := by
    unfold WBound
    rw [Nat.mul_one]
    exact ⟨weighted_X K (activeGrade a p) (.inl i,false),
      F.mono (weighted_X K (activeGrade a p) (.inl i,true)) (Nat.le_add_right _ _)⟩
  have hr : WBound F 0 p (z (.inr 1)) := by
    unfold WBound
    rw [Nat.mul_zero, Nat.zero_add]
    exact ⟨weighted_X K (activeGrade a p) (.inr 1,false),
      weighted_X K (activeGrade a p) (.inr 1,true)⟩
  simpa only [Nat.mul_zero,Nat.add_zero] using WBound.numeral (z := z) h hr

end Singmaster.FixedWide
