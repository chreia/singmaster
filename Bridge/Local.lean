module

public import Bridge.Bounds

@[expose] public section

open ArithmeticProofFramework Finset
noncomputable section

namespace Singmaster.Arithmetic

variable {V : Type} {X Y Z W : V → Type} {R : Type} [CommRing R]

abbrev Kernel {V : Type} (X Y : V → Type) (R : Type) := ∀ v, Y v → X v → R

def act [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (K : Kernel X Y R)
    (T : Arr X R) : Arr Y R :=
  fun y => ∑ x, (∏ v, K v (y v) (x v)) * T x

def prodK (K : Kernel X Y R) (J : Kernel Z W R) :
    Kernel (fun v => X v × Z v) (fun v => Y v × W v) R :=
  fun v y x => K v y.1 x.1 * J v y.2 x.2

def selectK [∀ v, DecidableEq (X v)] (f : ∀ v, Y v → X v) : Kernel X Y R :=
  fun v y x => if x = f v y then 1 else 0

def pairEquiv (X Z : V → Type) : (∀ v, X v × Z v) ≃ (∀ v, X v) × (∀ v, Z v) where
  toFun z := (fun v => (z v).1, fun v => (z v).2)
  invFun z := fun v => (z.1 v, z.2 v)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Z v)]

theorem act_prod (K : Kernel X Y R) (J : Kernel Z W R) (T : Arr X R) (U : Arr Z R) :
    act (prodK K J) (pair T U) = pair (act K T) (act J U) := by
  funext y
  simp only [act, prodK, pair, Finset.prod_mul_distrib, sum_mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (pairEquiv X Z) _ _ fun z => ?_
  exact mul_mul_mul_comm _ _ _ _

theorem act_select [∀ v, DecidableEq (X v)] (f : ∀ v, Y v → X v) (T : Arr X R) :
    act (selectK f) T = fun y => T fun v => f v (y v) := by
  funext y
  unfold act selectK
  rw [Fintype.sum_eq_single (fun v => f v (y v))]
  · simp
  · intro z hz
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hz
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ v) (ite_eq_right hv)) _

theorem extend_act (K : Kernel X Y ℤ) (T : Arr X ℤ) :
    extend (act K T) = applyTensorMaps (fun v i j => (K v i j : ℚ)) (extend T) := by
  funext y
  simp [extend, act, applyTensorMaps]

theorem reduce_act (p : ℕ) (K : Kernel X Y ℤ) (T : Arr X ℤ) :
    reduce p (act K T) = act (fun v i j => (K v i j : ZMod p)) (reduce p T) := by
  funext y
  simp [reduce, act]

theorem integral_act {p : ℕ} [NeZero p] (K : Kernel X Y (ZMod p)) (T : Arr X ℤ) :
    ∃ U : Arr Y ℤ, reduce p U = act K (reduce p T) ∧
      IsRationalTensorRestriction (extend U) (extend T) := by
  let J : Kernel X Y ℤ := fun v y x => (K v y x).val
  refine ⟨act J T, ?_, ?_⟩
  · rw [reduce_act]
    simp [J]
  · rw [extend_act]
    exact ⟨_, fun _ => rfl⟩

namespace Stage

variable [∀ v, Fintype (Y v)] {p : ℕ} [NeZero p] {s : Stage V} {a : ℝ} {T : Arr X (ZMod p)}

theorem Upper.map (hb : s.Upper T a) (K : Kernel X Y (ZMod p)) :
    s.Upper (act K T) a := by
  classical
  obtain ⟨W, hW, E, L, he, hc, hs⟩ := hb
  let idK : Kernel W W (ZMod p) := selectK (fun _ x => x)
  obtain ⟨U, hu, hres⟩ := integral_act (prodK K idK) L
  refine ⟨W, hW, E, U, he, ?_, ?_⟩
  · rw [hu, hc, act_prod]
    have : act idK (reduce p E) = reduce p E := act_select (fun _ x => x) _
    rw [this]
  · intro hn
    have hL : L ≠ 0 := by
      rintro rfl
      apply hn
      obtain ⟨J, hJ⟩ := hres
      apply extend_eq_zero.mp
      funext x
      simp [hJ, applyTensorMaps]
    exact (s.C.F.toTensorValuation.finrankBound hres s.y).trans (hs hL)

theorem Upper.select (hb : s.Upper T a) (f : ∀ v, Y v → X v) :
    s.Upper (X := Y) (fun y => T fun v => f v (y v)) a := by
  classical
  simpa only [act_select] using hb.map (selectK f)

theorem Upper.relabel (hb : s.Upper T a) (e : ∀ v, Y v ≃ X v) :
    s.Upper (Stage.relabel e T) a := hb.select (fun v => e v)

variable {M : Type} [Fintype M] [DecidableEq M]

theorem cost_diag (M : Type) [Fintype M] [DecidableEq M] {S : Finset V}
    (hS : S.Nonempty) : s.cost (diag M S) =
    Flat.Vleft (fun i : S => s.y i) * Real.log (Fintype.card M) := by
  have : Nonempty S := hS.to_subtype
  unfold cost
  rw [extend_diag, s.C.F.logCard_2, s.C.F.vleftIdentity]

theorem cost_wire (M : Type) [Fintype M] [DecidableEq M] (i j : V) :
    s.cost (diag M {i,j}) = dist (s.y i) (s.y j) * Real.log (Fintype.card M) := by
  unfold cost
  rw [extend_diag, s.C.F.logCard_4, TensorValuation.d, s.C.F.vleftIdentity,
    FlatRealization.vleftEqDist]

def chooseK (S : Finset V) (d : M) (K : M → Kernel X Y R) :
    Kernel (fun v => X v × M) Y R :=
  fun v y z => if v ∈ S ∨ z.2 = d then K z.2 v y z.1 else 0

omit [∀ v, Fintype (Y v)] in
theorem act_choose_over {S : Finset V} (hS : S.Nonempty) (d : M)
    (K : M → Kernel X Y R) (B : Arr X R)
    (hoff : ∀ v ∉ S, ∀ i, K i v = K d v) :
    act (chooseK S d K) (pair B ((fun z => (diag M S z : R)))) = ∑ i, act (K i) B := by
  classical
  obtain ⟨i, hi⟩ := hS
  let g (m : M) (v : V) := if v ∈ S then m else d
  have ginj : Function.Injective g := by
    intro a b h
    simpa [g, hi] using congrFun h i
  funext y
  rw [Finset.sum_apply]
  unfold act
  rw [← Equiv.sum_comp (pairEquiv X (fun _ => M)).symm, Fintype.sum_prod_type, Finset.sum_comm
    (s := (univ : Finset M))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_subset (show univ.image g ⊆ univ from subset_univ _) ?_, sum_image ginj.injOn]
  · refine sum_congr rfl fun m _ => ?_
    have heq : ∀ u ∈ S, ∀ v ∈ S, g m u = g m v := by
      intro u hu v hv
      simp [g, hu, hv]
    have hpair : pair B ((fun z => (diag M S z : R))) ((pairEquiv X (fun _ => M)).symm (x, g m)) =
        B x := by
      change B x * (fun z => (diag M S z : R)) (g m) = _
      simp only [diag, ite_eq_left heq, Int.cast_one, mul_one]
    rw [hpair]
    refine congrArg (fun c => c * B x) (prod_congr rfl fun v _ => ?_)
    change chooseK S d K v (y v) (x v, g m v) = _
    by_cases hv : v ∈ S
    · simp [g, chooseK, hv]
    · simp [g, chooseK, hv, hoff v hv m]
  · intro z _ hz
    by_cases h : ∀ u ∈ S, ∀ v ∈ S, z u = z v
    · obtain ⟨v, hv⟩ := Function.ne_iff.mp (show g (z i) ≠ z from
        fun hh => hz (mem_image.mpr ⟨_, mem_univ _, hh⟩))
      have hout : v ∉ S := by
        intro hv'
        exact hv (by simpa [g, hv'] using h i hi v hv')
      have hd : z v ≠ d := fun he => hv (by simp [g, hout, he])
      apply mul_eq_zero_of_left
      refine Finset.prod_eq_zero (mem_univ v) ?_
      change chooseK S d K v (y v) (x v, z v) = 0
      simp [chooseK, hout, hd]
    · apply mul_eq_zero_of_right
      change B x * (fun z => (diag M S z : R)) z = _
      simp [diag, h]

omit [∀ v, Fintype (Y v)] [NeZero p] in
theorem act_choose {S : Finset V} (hS : S.Nonempty) (d : M)
    (K : M → Kernel X Y (ZMod p)) (B : Arr X (ZMod p))
    (hoff : ∀ v ∉ S, ∀ i, K i v = K d v) :
    act (chooseK S d K) (pair B (reduce p (diag M S))) = ∑ i, act (K i) B :=
  act_choose_over hS d K B hoff

theorem Upper.selector {S : Finset V} (hb : s.Upper T a) (hS : S.Nonempty) (d : M)
    (K : M → Kernel X Y (ZMod p)) (hoff : ∀ v ∉ S, ∀ i, K i v = K d v) :
    s.Upper (∑ i, act (K i) T)
      (a + Flat.Vleft (fun i : S => s.y i) * Real.log (Fintype.card M)) := by
  have : Nonempty V := hS.to_subtype.map Subtype.val
  rw [← act_choose hS d K T hoff, ← cost_diag (s := s) M hS]
  exact (hb.product upper_reduce).map _

theorem Upper.link (hb : s.Upper T a) (u v : V) (d : M)
    (K : M → Kernel X Y (ZMod p)) (hoff : ∀ w ∉ ({u,v} : Finset V), ∀ i, K i w = K d w) :
    s.Upper (∑ i, act (K i) T)
      (a + dist (s.y u) (s.y v) * Real.log (Fintype.card M)) := by
  have : Nonempty V := ⟨u⟩
  rw [← act_choose (by simp : ({u,v} : Finset V).Nonempty) d K T hoff,
      ← cost_wire (s := s) M u v]
  exact (hb.product upper_reduce).map _

/-- Two independent finite summations. Each summation index is read
at just the two sites at its endpoints. -/
theorem Upper.links {N : Type} [Fintype N] [DecidableEq N]
    (hb : s.Upper T a) (u z v : V) (d : M) (e : N)
    (K : M → N → Kernel X Y (ZMod p))
    (h₁ : ∀ w ∉ ({u,z} : Finset V), ∀ i j, K i j w = K d j w)
    (h₂ : ∀ w ∉ ({z,v} : Finset V), ∀ i j, K i j w = K i e w) :
    s.Upper (∑ i, ∑ j, act (K i j) T)
      (a + dist (s.y u) (s.y z) * Real.log (Fintype.card M)
         + dist (s.y z) (s.y v) * Real.log (Fintype.card N)) := by
  have : Nonempty V := ⟨u⟩
  have h (j : N) := act_choose (by simp : ({u,z} : Finset V).Nonempty) d
    (fun i => K i j) T (fun w hw i => h₁ w hw i j)
  rw [sum_comm]
  simp_rw [← h]
  rw [← cost_wire (s := s) M u z]
  apply (hb.product upper_reduce).link z v e
  intro w hw j
  funext y x
  simp only [chooseK, h₂ w hw _ j]

end Stage
end Singmaster.Arithmetic
