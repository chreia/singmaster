module

public import Bridge.Masks

/-!
# Placing an ordinary coefficient in the rectangle

The ambient alphabet is constant. Each site reads only its own fields.
The outer coordinates record representatives of the mask symbols.
-/

@[expose] public section
open ArithmeticProofFramework Finset Real
noncomputable section
namespace Singmaster.Arithmetic

abbrev Feature (Λ J L P R E K : Type) := Λ → J → L → P → R → E → K
abbrev Cell (X Λ J L P R E : Type) :=
  (X × X) × (Λ × J) × (L × P) × (R × E)

variable {X Λ J L P R E K A N : Type} [DecidableEq A] [DecidableEq N]

open Site

def letter [MulZeroOneClass K] (α : X → A) (ν : X → N)
    (O : Feature Λ J L P R E K) (T : Λ → X → X → K) :
    Arr (fun _ : Site => Cell X Λ J L P R E) K :=
  fun z => O (z m).2.1.1 (z m).2.1.2 (z l).2.2.1.1 (z u).2.2.1.2
      (z r).2.2.2.1 (z t).2.2.2.2 *
    guarded α ν (T (z m).2.1.1) (fun i => (z i).1)

variable (α : X → A) (ν : X → N)
    (O : Feature Λ J L P R E ℤ) (T : Λ → X → X → ℤ)

theorem extend_letter : extend (letter α ν O T) =
    letter α ν (fun i j b c d e => (O i j b c d e : ℚ)) (fun i y x => (T i y x : ℚ)) := by
  funext z
  simp [extend,letter,guarded]

theorem reduce_letter (p : ℕ) : reduce p (letter α ν O T) =
    letter α ν (fun i j b c d e => (O i j b c d e : ZMod p))
      (fun i y x => (T i y x : ZMod p)) := by
  funext z
  simp [reduce,letter,guarded]

theorem reads_letter : Reads active (letter α ν O T) := by
  intro x y h
  simp only [letter,guarded,h a (by decide),h u (by decide),h l (by decide),h m (by decide),
    h r (by decide),h t (by decide)]

theorem letter_ne (i : Λ) (j : J) (b : L) (c : P) (d : R) (e : E)
    (ho : O i j b c d e ≠ 0) (ht : T i ≠ 0) : letter α ν O T ≠ 0 := by
  obtain ⟨y,hy⟩ := Function.ne_iff.mp ht
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hy
  refine Function.ne_iff.mpr ⟨fun _ => ((x,y),(i,j),(b,c),(d,e)),?_⟩
  simpa [letter,guarded,ho] using hx

theorem small_letter {x y : ℝ}
    (hO : ∀ i j b c d e, |(O i j b c d e : ℝ)| ≤ exp x)
    (hT : ∀ i j k, |(T i j k : ℝ)| ≤ exp y) : Small (letter α ν O T) (x+y) := by
  intro z
  unfold letter guarded
  split
  · rw [Int.cast_mul,abs_mul,exp_add]
    exact mul_le_mul (hO _ _ _ _ _ _) (hT _ _ _) (abs_nonneg _) (exp_pos _).le
  · simp [le_of_lt (exp_pos _)]

theorem Reads.pad {V I : Type} {X : V → Type} {S : Finset V} {U : Arr X ℤ}
    (h : Reads S U) : Reads S (Arithmetic.pad I U) := by
  intro x y he
  apply h
  exact fun v hv => congrArg Prod.fst (he v hv)

theorem reads_stacked {V I : Type} {X : V → Type} {S : Finset V} {U : I → Arr X ℤ}
    {i : V} (hi : i ∈ S) (h : ∀ j, Reads S (U j)) : Reads S (stack i U) := by
  intro x y he
  unfold stack
  rw [he i hi]
  exact h _ _ _ (fun v hv => congrArg Prod.fst (he v hv))

namespace Site

theorem prod_sites {K : Type} [CommMonoid K] (f : Site → K) :
    ∏ i, f i = f a * (f u * (f l * (f m * (f r * (f t * (f z * (f v * f w))))))) := by
  rw [show (univ : Finset Site) = {a,u,l,m,r,t,z,v,w} by decide]
  simp

end Site

namespace Stage

variable [Fintype X] [Fintype Λ] [Fintype J] [Fintype L] [Fintype P] [Fintype R]
    [Fintype E] [Fintype A] [Fintype N] (s : Stage Site)

theorem value_base [DecidableEq X] [Nonempty X] (T : Λ → X → X → ℚ) :
    s.value (X := fun _ : Site => Cell X Λ J L P R E)
      (fun z => guarded α ν (T (z m).2.1.1) (fun i => (z i).1)) ≤
      dist (s.y a) (s.y l) * log (Fintype.card A) +
      dist (s.y l) (s.y m) * log (Fintype.card X) +
      dist (s.y m) (s.y t) * log (Fintype.card N) := by
  have : Nonempty A := Nonempty.map α inferInstance
  have : Nonempty N := Nonempty.map ν inferInstance
  let H := Cell X Λ J L P R E
  let F : Arr (fun _ : Site => H) ℚ :=
    fun z => if α (z a).1.1 = α (z l).1.1 then 1 else 0
  let G : Arr (fun _ : Site => H) ℚ :=
    fun z => if ν (z m).1.2 = ν (z t).1.2 then 1 else 0
  let M : Arr (fun _ : Site => H) ℚ := fun z => T (z m).2.1.1 (z m).1.2 (z l).1.1
  have hf := s.value_guard (X := fun _ => H) a l (fun z => α z.1.1) (fun z => α z.1.1)
  have hg := s.value_guard (X := fun _ => H) m t (fun z => ν z.1.2) (fun z => ν z.1.2)
  have hm := s.value_matrix (X := fun _ => H) l m (fun z => z.1.1)
    (fun i z => T z.2.1.1 z.1.2 i)
  apply le_trans _ ((s.value_hadamard (F*M) G).trans (add_le_add
    ((s.value_hadamard F M).trans (add_le_add hf hm)) hg))
  apply le_of_eq
  congr 1
  funext z
  simp only [Pi.mul_apply,F,G,M,guarded]
  split_ifs <;> simp_all

omit [Fintype A] [Fintype N] [DecidableEq A] [DecidableEq N] in
theorem value_features {I : Type} [Fintype I] [Nonempty I]
    (O : Feature Λ J L P R E ℚ)
    (f : I → L → ℚ) (g : I → P → ℚ) (h : I → R → ℚ) (k : I → E → ℚ)
    (q : Λ → J → I → ℚ)
    (hO : ∀ j b c d e p, O j b c d e p = ∑ i, q j b i * ((f i c * g i d) * (h i e * k i p))) :
    s.value (X := fun _ : Site => Cell X Λ J L P R E)
      (fun z => O (z m).2.1.1 (z m).2.1.2 (z l).2.2.1.1 (z u).2.2.1.2
        (z r).2.2.2.1 (z t).2.2.2.2) ≤
      Flat.Vleft (fun i : Site.ordinary => s.y i) * log (Fintype.card I) := by
  classical
  let H := Cell X Λ J L P R E
  let w' (i : I) : Site → H → ℚ
    | .l, arg => f i arg.2.2.1.1
    | .u, arg => g i arg.2.2.1.2
    | .r, arg => h i arg.2.2.2.1
    | .t, arg => k i arg.2.2.2.2
    | .m, arg => q arg.2.1.1 arg.2.1.2 i
    | _, _ => 1
  have hs : Site.ordinary.Nonempty := ⟨m,by decide⟩
  have hu := s.value_routed (1 : Arr (fun _ : Site => H) ℚ) hs (Classical.arbitrary I)
    (Y := fun _ => H) (fun _ _ => id) w' (fun _ _ _ => rfl)
    (fun j hj i => by cases j <;> simp [Site.ordinary] at hj <;> rfl)
  rw [s.value_const m,zero_add,cost_diag _ hs] at hu
  apply le_trans _ hu
  apply le_of_eq
  congr 1
  funext z
  rw [hO]
  refine sum_congr rfl fun i _ => ?_
  rw [Site.prod_sites]
  simp [w']
  ring

theorem letter_upper [DecidableEq X] [Nonempty X] {I : Type} [Fintype I] [Nonempty I]
    (f : I → L → ℚ) (g : I → P → ℚ) (h : I → R → ℚ) (k : I → E → ℚ)
    (q : Λ → J → I → ℚ)
    (hO : ∀ j b c d e p, (O j b c d e p : ℚ) = ∑ i, q j b i * ((f i c * g i d) * (h i e * k i p))) :
    s.cost (letter α ν O T) ≤
      dist (s.y a) (s.y l) * log (Fintype.card A) +
      dist (s.y l) (s.y m) * log (Fintype.card X) +
      dist (s.y m) (s.y t) * log (Fintype.card N) +
      Flat.Vleft (fun i : Site.ordinary => s.y i) * log (Fintype.card I) := by
  rw [← value_extend,extend_letter,add_comm]
  exact (s.value_hadamard _ _).trans (add_le_add (s.value_features (X := X)
    (fun i j b c d e => (O i j b c d e : ℚ)) f g h k q hO)
    (s.value_base α ν (fun i y x => (T i y x : ℚ))))

end Stage
end Singmaster.Arithmetic
