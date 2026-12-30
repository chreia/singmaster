module

public import Bridge.Powers

/-!
# Local operations on bounded powers

The choice of a local operation is encoded by one diagonal on the sites
that can read it. Taking powers afterwards preserves that price.
-/

@[expose] public section
open ArithmeticProofFramework Finset
noncomputable section
namespace Singmaster.Arithmetic

variable {V R : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [CommRing R]
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def powerK (j : ℕ) (K : Kernel X Y R) :
    Kernel (fun v => Fin j → X v) (fun v => Fin j → Y v) R :=
  fun v y x => ∏ i, K v (y i) (x i)

omit [∀ v, Fintype (Y v)] in
theorem power_act (j : ℕ) (K : Kernel X Y R) (T : Arr X R) :
    power j (act K T) = act (powerK j K) (power j T) := by
  let e : (∀ v, Fin j → X v) ≃ (Fin j → ∀ v, X v) := {
    toFun := fun x i v => x v i
    invFun := fun x v i => x i v
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  funext y
  unfold power act powerK
  rw [Fintype.prod_sum]
  symm
  refine Fintype.sum_equiv e _ _ fun x => ?_
  rw [prod_mul_distrib, prod_comm]
  rfl

def scaleK [∀ v, DecidableEq (X v)] (u : V) (c : R) : Kernel X X R :=
  fun v y x => if x = y then (if v = u then c else 1) else 0

theorem act_scale [∀ v, DecidableEq (X v)] (u : V) (c : R) (T : Arr X R) :
    act (scaleK u c) T = c • T := by
  funext y
  unfold act scaleK
  rw [Fintype.sum_eq_single y]
  · simp
  · intro z hz
    obtain ⟨v,hv⟩ := Function.ne_iff.mp hz
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ v) (ite_eq_right hv)) _

namespace Stage
variable {p k : ℕ} [NeZero p] {s : Stage V} {a b E F : ℝ}
    {T : Arr X (ZMod p)} {U : Arr Y (ZMod p)}

def Short (s : Stage V) (k : ℕ) (T : Arr X (ZMod p)) (a E : ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ k → s.Upper (power j T) (j*a + E)

omit [NeZero p] in
theorem Upper.short (ht : s.Upper T a) (k : ℕ) : s.Short k T a 0 := by
  intro j hj _
  rw [add_zero]
  exact ht.pow hj.ne'

omit [NeZero p] in
theorem Short.mono (ht : s.Short k T a E) (hab : a ≤ b) (hef : E ≤ F) :
    s.Short k T b F := by
  intro j hj hk
  exact (ht j hj hk).mono (by gcongr)

theorem Short.map (ht : s.Short k T a E) (K : Kernel X Y (ZMod p)) :
    s.Short k (act K T) a E := by
  intro j hj hk
  rw [power_act]
  exact (ht j hj hk).map _

theorem Short.select (ht : s.Short k T a E) (f : ∀ v, Y v → X v) :
    s.Short k (X := Y) (fun y => T fun v => f v (y v)) a E := by
  classical
  rw [← act_select]
  exact ht.map _

theorem Short.smul (ht : s.Short k T a E) (u : V) (c : ZMod p) :
    s.Short k (c • T) a E := by
  classical
  rw [← act_scale u]
  exact ht.map _

theorem Short.product (ht : s.Short k T a E) (hu : s.Short k U b F) :
    s.Short k (pair T U) (a+b) (E+F) := by
  intro j hj hk
  have h := ((ht j hj hk).product (hu j hj hk)).select
    (fun v (z : Fin j → X v × Y v) => (fun i => (z i).1, fun i => (z i).2))
  rw [show (j : ℝ)*(a+b)+(E+F) = (j*a+E) + (j*b+F) by ring]
  unfold power pair
  simp only [prod_mul_distrib]
  exact h

theorem Short.attach (ht : s.Short k T a E) (hu : s.Upper U b) :
    s.Short k (pair T U) (a+b) E := by
  simpa using ht.product (hu.short k)

theorem Short.selector {M : Type} [Fintype M] [DecidableEq M] {S : Finset V}
    (ht : s.Short k T a E) (hS : S.Nonempty) (d : M)
    (K : M → Kernel X Y (ZMod p)) (hoff : ∀ v ∉ S, ∀ i, K i v = K d v) :
    s.Short k (∑ i, act (K i) T)
      (a + Flat.Vleft (fun i : S => s.y i) * Real.log (Fintype.card M)) E := by
  have : Nonempty V := hS.to_subtype.map Subtype.val
  rw [← act_choose hS d K T hoff, ← cost_diag (s := s) M hS]
  exact (ht.attach upper_reduce).map _

end Stage
end Singmaster.Arithmetic
