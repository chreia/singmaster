module

public import Bridge.Geometry

/-!
# Finite rational contractions

A selector at a single site has zero price. With two sites it costs
their distance times the logarithm of the number of choices.
-/

@[expose] public section
open ArithmeticProofFramework Finset
noncomputable section
namespace Singmaster.Arithmetic.Stage

variable {V I : Type} [Fintype V] [DecidableEq V] {X Y : V → Type}
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [Fintype I] [DecidableEq I]
    {S : Finset V} (s : Stage V)

theorem value_hadamard (T U : Arr X ℚ) :
    s.value (T*U) ≤ s.value T + s.value U :=
  (s.value_select (fun v (z : X v) => (z,z)) (pair T U)).trans (s.value_pair_le T U)

theorem value_const (s : Stage V) (u : V) : s.value (1 : Arr X ℚ) = 0 := by
  refine le_antisymm ?_ (s.value_nonneg _)
  apply (s.value_select (fun v (_ : X v) => ()) (1 : Arr (fun _ : V => Unit) ℚ)).trans
  have he : (1 : Arr (fun _ : V => Unit) ℚ) = extend (diag Unit {u,u}) := by
    funext z
    simp [extend,diag]
  rw [he,value_extend,cost_wire]
  simp

theorem value_select_sum (T : Arr X ℚ) (hS : S.Nonempty) (d : I)
    (K : I → Kernel X Y ℚ) (hoff : ∀ v ∉ S, ∀ i, K i v = K d v) :
    s.value (∑ i, act (K i) T) ≤ s.value T + s.cost (diag I S) := by
  rw [← act_choose_over hS d K T hoff]
  exact (s.value_act _ _).trans (s.value_pair_le T (extend (diag I S)))

theorem value_routed (T : Arr X ℚ) (hS : S.Nonempty) (d : I)
    (f : I → ∀ v, Y v → X v) (w : I → ∀ v, Y v → ℚ)
    (hf : ∀ v ∉ S, ∀ i, f i v = f d v) (hw : ∀ v ∉ S, ∀ i, w i v = w d v) :
    s.value (X := Y) (fun z => ∑ i, (∏ v, w i v (z v)) * T (fun v => f i v (z v))) ≤
      s.value T + s.cost (diag I S) := by
  classical
  have h := s.value_select_sum T hS d (fun i => pullK (f i) (w i)) (by
    intro v hv i
    funext y x
    simp only [pullK,hf v hv i,hw v hv i])
  apply le_trans _ h
  apply le_of_eq
  congr 1
  funext z
  unfold Arr
  rw [Finset.sum_apply]
  simp only [act_pull,pull]

theorem value_local (u : V) (T : Arr X ℚ) (d : I)
    (f : I → ∀ v, Y v → X v) (w : I → Y u → ℚ)
    (hf : ∀ v, v ≠ u → ∀ i, f i v = f d v) :
    s.value (X := Y) (fun z => ∑ i, w i (z u) * T (fun v => f i v (z v))) ≤
      s.value T := by
  let W (i : I) (v : V) (y : Y v) := if h : v = u then w i (h ▸ y) else 1
  have h := s.value_routed T (S := {u,u}) (by simp) d f W
    (by simpa using hf) (by
      intro v hv i
      have hne : v ≠ u := by simpa using hv
      funext x
      simp [W,hne])
  have he (z : ∀ v, Y v) (i : I) : (∏ v, W i v (z v)) = w i (z u) := by
    rw [Fintype.prod_eq_single u]
    · simp [W]
    · intro v hv
      simp [W,hv]
  rw [cost_wire,dist_self,zero_mul,add_zero] at h
  simp only [he] at h
  exact h

theorem value_link [Nonempty I] (u v : V) (A : I → X u → ℚ) (B : I → X v → ℚ) :
    s.value (X := X) (fun z => ∑ i, A i (z u) * B i (z v)) ≤
      dist (s.y u) (s.y v) * Real.log (Fintype.card I) := by
  let w (i : I) (t : V) (x : X t) :=
    (if h : t = u then A i (h ▸ x) else 1) * (if h : t = v then B i (h ▸ x) else 1)
  have h := s.value_routed (S := {u,v}) (1 : Arr X ℚ) (by simp)
    (Classical.arbitrary I) (fun _ _ => id) w (fun _ _ _ => rfl)
    (by
      intro t ht i
      simp only [mem_insert,mem_singleton,not_or] at ht
      funext x
      simp [w,ht.1,ht.2])
  rw [cost_wire,s.value_const u,zero_add] at h
  have hw (i : I) (z : ∀ t, X t) : (∏ t, w i t (z t)) = A i (z u) * B i (z v) := by
    unfold w
    rw [prod_mul_distrib]
    congr 1
    · rw [Fintype.prod_eq_single u]
      · simp
      · intro t ht
        simp [ht]
    · rw [Fintype.prod_eq_single v]
      · simp
      · intro t ht
        simp [ht]
  simp only [hw,Pi.one_apply,mul_one] at h
  exact h

theorem value_guard [Nonempty I] (u v : V) (A : X u → I) (B : X v → I) :
    s.value (X := X) (fun z => if A (z u) = B (z v) then 1 else 0) ≤
      dist (s.y u) (s.y v) * Real.log (Fintype.card I) := by
  have h := s.value_link (X := X) u v (fun i x => if A x = i then 1 else 0)
    (fun i y => if i = B y then 1 else 0)
  simpa using h

theorem value_matrix [Nonempty I] (u v : V) (A : X u → I) (B : I → X v → ℚ) :
    s.value (X := X) (fun z => B (A (z u)) (z v)) ≤
      dist (s.y u) (s.y v) * Real.log (Fintype.card I) := by
  simpa using s.value_link (X := X) u v (fun i x => if A x = i then 1 else 0) B

theorem value_wire (I : Type) [Fintype I] [DecidableEq I] (u v : V) :
    s.value (X := fun _ => I) (fun z => if z u = z v then 1 else 0) =
      dist (s.y u) (s.y v) * Real.log (Fintype.card I) := by
  rw [← cost_wire,← value_extend]
  congr 1
  funext z
  have he : (∀ w ∈ ({u,v} : Finset V), ∀ t ∈ ({u,v} : Finset V), z w = z t) ↔ z u = z v := by
    simp only [mem_insert, mem_singleton]
    grind
  simp only [extend,diag,he]
  split <;> simp

end Singmaster.Arithmetic.Stage


namespace Singmaster.Arithmetic.Stage
open ArithmeticProofFramework Finset

/-- Sum a coordinate out at a single site when every site has the same
alphabet. -/
theorem sum_at {V X Y I : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
    [Fintype I] [Nonempty I] (s : Stage V) (u : V) (T : Arr (fun _ : V => X) ℚ)
    (f : V → Y → X) (g : I → Y → X) (w : I → Y → ℚ) :
    s.value (X := fun _ => Y) (fun z => ∑ i, w i (z u) *
      T (fun v => if v = u then g i (z v) else f v (z v))) ≤ s.value T := by
  classical
  exact s.value_local (Y := fun _ => Y) u T (Classical.arbitrary I)
    (fun i v z => if v = u then g i z else f v z) w (by
      intro v hv i
      simp [hv])

end Singmaster.Arithmetic.Stage
