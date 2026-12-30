module

public import Bridge.Local

/-!
# Moving a single index across a fixed set of sites

Every unmentioned index is kept at its site. All formulas also apply
when some of the sites agree.
-/

@[expose] public section

open Finset ArithmeticProofFramework
noncomputable section

namespace Singmaster.Arithmetic

variable {V Q I J H : Type} {X : V → Type} {R : Type} [CommRing R]

/-- The index of a family of tensors sits at b. At the other sites its
unused copies do not constrain the entries. -/
def pin (b : V) (T : Q → Arr X R) : Arr (fun v => X v × Q) R :=
  fun x => T (x b).2 fun v => (x v).1

namespace Stage

variable [DecidableEq V] [∀ v, DecidableEq (X v)] [DecidableEq Q]

private def stepK (b : V) (d : Q) (A : V → H → Q → R) :
    Kernel (fun v => X v × Q) (fun v => X v × H) R :=
  fun v y x => if x.1 = y.1 ∧ (v = b ∨ x.2 = d) then A v y.2 x.2 else 0

variable [Fintype V] [∀ v, Fintype (X v)] [Fintype Q]

private theorem act_step (b : V) (d : Q) (A : V → H → Q → R) (T : Q → Arr X R)
    (y : ∀ v, X v × H) :
    act (stepK b d A) (pin b T) y =
      ∑ j, (∏ v, A v (y v).2 (if v = b then j else d)) * T j (fun v => (y v).1) := by
  let g (j : Q) : ∀ v, X v × Q := fun v => ((y v).1, if v = b then j else d)
  have gi : Function.Injective g := by
    intro j j' e
    simpa [g] using congrArg Prod.snd (congrFun e b)
  unfold act
  rw [← sum_subset (show univ.image g ⊆ univ from subset_univ _) ?_, sum_image gi.injOn]
  · refine sum_congr rfl fun j _ => ?_
    have he : pin b T (g j) = T j (fun v => (y v).1) := by simp [pin, g]
    rw [he]
    refine congrArg (fun c => c * _) (prod_congr rfl fun v _ => ?_)
    by_cases hv : v = b <;> simp [stepK, g, hv]
  · intro z _ hz
    obtain ⟨v, hv⟩ := Function.ne_iff.mp (show g (z b).2 ≠ z from
      fun e => hz (mem_image.mpr ⟨_, mem_univ _, e⟩))
    refine mul_eq_zero_of_left (prod_eq_zero (mem_univ v) (ite_eq_right ?_)) _
    rintro ⟨h, rfl | h'⟩
    · exact hv (Prod.ext h.symm (by simp [g]))
    · apply hv
      refine Prod.ext h.symm ?_
      by_cases h₀ : v = b
      · subst v; simp [g]
      · simp [g, h₀, h']

variable {p : ℕ} [NeZero p] [Fintype H] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  [Nonempty Q] {s : Stage V} {T : Q → Arr X (ZMod p)} {x : ℝ} {a b z : V}

def path (a z b : V) (T : Q → Arr X R) (A : I → H → R)
    (C : I → J → H → R) (B : J → H → Q → R) : Arr (fun v => X v × H) R :=
  fun y => ∑ i, ∑ j, ∑ q,
    (A i (y a).2 * C i j (y z).2 * B j (y b).2 q) * T q (fun v => (y v).1)

omit [∀ v, DecidableEq (X v)] [DecidableEq Q] in
theorem Upper.path (hb : s.Upper (pin b T) x) (a z : V)
    (A : I → H → ZMod p) (C : I → J → H → ZMod p) (B : J → H → Q → ZMod p) :
    s.Upper (Stage.path a z b T A C B)
      (x + dist (s.y a) (s.y z) * Real.log (Fintype.card I)
         + dist (s.y z) (s.y b) * Real.log (Fintype.card J)) := by
  classical
  let i₀ : I := Classical.arbitrary _
  let j₀ : J := Classical.arbitrary _
  let d : Q := Classical.arbitrary _
  let K (i : I) (j : J) (v : V) (h : H) (q : Q) :=
    (if v = a then A i h else 1) * (if v = z then C i j h else 1) *
      (if v = b then B j h q else 1)
  have hh := hb.links a z b i₀ j₀ (fun i j => stepK (X := X) b d (K i j)) (by
    intro v hv i j
    simp only [mem_insert, mem_singleton, not_or] at hv
    funext y u
    simp [stepK, K, hv.1, hv.2]) (by
    intro v hv i j
    simp only [mem_insert, mem_singleton, not_or] at hv
    funext y u
    simp [stepK, K, hv.1, hv.2])
  convert hh using 1
  funext y
  unfold Stage.path
  rw [Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [act_step]
  simp only [K, prod_mul_distrib]
  simp

omit [∀ v, DecidableEq (X v)] [DecidableEq Q] in
theorem Upper.move (hb : s.Upper (pin b T) x) (a : V) :
    s.Upper (pin a T) (x + dist (s.y a) (s.y b) * Real.log (Fintype.card Q)) := by
  classical
  have h := hb.path a a (fun (_ : Unit) (_ : Q) => 1)
    (fun _ (j h : Q) => if j = h then 1 else 0)
    (fun j _ q => if q = j then 1 else 0)
  rw [dist_self, zero_mul, add_zero] at h
  convert h using 1
  funext y
  simp [Stage.path, pin]

end Stage
end Singmaster.Arithmetic
