module

public import Bridge.Cell

/-!
# Simultaneous local summation

Independent indices at several sites are summed by one local map at
each site. A pivot sums a family in which only one local map varies.
-/

@[expose] public section
open ArithmeticProofFramework Finset
noncomputable section
namespace Singmaster.Arithmetic

variable {V R I : Type} [DecidableEq V] {X Y F : V → Type} [CommRing R]

def pivot [Fintype I] (u : V) (d : I) (K : I → Kernel X Y R) : Kernel X Y R :=
  fun v y x => if v = u then ∑ i, K i v y x else K d v y x

variable [Fintype V] [∀ v, Fintype (X v)]

theorem act_pivot [Fintype I] (u : V) (d : I) (K : I → Kernel X Y R)
    (h : ∀ v, v ≠ u → ∀ i, K i v = K d v) (T : Arr X R) :
    act (pivot u d K) T = ∑ i, act (K i) T := by
  funext y
  unfold Arr
  rw [Finset.sum_apply]
  unfold act
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul]
  congr 1
  rw [← mul_prod_erase _ _ (mem_univ u)]
  simp only [pivot, ite_true, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← mul_prod_erase _ (fun v => K i v (y v) (x v)) (mem_univ u)]
  congr 1
  apply prod_congr rfl
  intro v hv
  rw [ite_eq_right (mem_erase.mp hv).1,h v (mem_erase.mp hv).1 i]

variable [∀ v, Fintype (F v)]

def many (K : ∀ v, F v → Y v → X v → R) : Kernel X Y R :=
  fun v y x => ∑ i, K v i y x

theorem act_many (K : ∀ v, F v → Y v → X v → R) (T : Arr X R) :
    act (many K) T = ∑ i : ∀ v, F v, act (fun v => K v (i v)) T := by
  funext z
  unfold Arr
  rw [Finset.sum_apply]
  unfold act many
  rw [sum_comm (s := (univ : Finset (∀ v, F v)))]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul,Fintype.prod_sum]

namespace Stage

variable [∀ v, Fintype (Y v)]

theorem value_many (s : Stage V) (T : Arr X ℚ)
    (f : ∀ v, F v → Y v → X v) (w : ∀ v, F v → Y v → ℚ) :
    s.value (X := Y) (fun z => ∑ i : ∀ v, F v, (∏ v, w v (i v) (z v)) *
      T (fun v => f v (i v) (z v))) ≤ s.value T := by
  classical
  let K (v : V) (i : F v) (y : Y v) (x : X v) :=
    if x = f v i y then w v i y else 0
  have h := s.value_act (many K) T
  rw [act_many] at h
  apply le_trans _ h
  apply le_of_eq
  congr 1
  funext z
  unfold Arr
  rw [Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  exact (congrFun (act_pull (fun v => f v (i v)) (fun v => w v (i v)) T) z).symm

end Stage

namespace Site

def Inputs (J L P R E : Type) : Site → Type
  | .l => L
  | .u => P
  | .r => R
  | .t => E
  | .m => J
  | _ => Unit

variable {J L P R' E : Type}

instance inputFinite [Fintype J] [Fintype L] [Fintype P] [Fintype R'] [Fintype E] :
    ∀ i, Fintype (Inputs J L P R' E i)
  | .l => inferInstanceAs (Fintype L)
  | .u => inferInstanceAs (Fintype P)
  | .r => inferInstanceAs (Fintype R')
  | .t => inferInstanceAs (Fintype E)
  | .m => inferInstanceAs (Fintype J)
  | .a | .v | .z | .w => inferInstanceAs (Fintype Unit)

def bundle (x : J × L × P × R' × E) : ∀ i, Inputs J L P R' E i
  | .l => x.2.1
  | .u => x.2.2.1
  | .r => x.2.2.2.1
  | .t => x.2.2.2.2
  | .m => x.1
  | .a | .v | .z | .w => ()

def inputEquiv (J L P R E : Type) :
    J × L × P × R × E ≃ (∀ i, Inputs J L P R E i) where
  toFun := bundle
  invFun f := (f m,f l,f u,f r,f t)
  left_inv := fun _ => rfl
  right_inv f := by funext i; cases i <;> rfl

theorem sum_inputs [Fintype J] [Fintype L] [Fintype P] [Fintype R'] [Fintype E]
    {K : Type} [AddCommMonoid K] (f : (∀ i, Inputs J L P R' E i) → K) :
    ∑ i, f i = ∑ j : J, ∑ b : L, ∑ c : P, ∑ d : R', ∑ e : E, f (bundle (j,b,c,d,e)) := by
  rw [← Equiv.sum_comp (inputEquiv J L P R' E)]
  simp only [Fintype.sum_prod_type]
  rfl

end Site
end Singmaster.Arithmetic
