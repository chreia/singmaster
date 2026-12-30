module

public import Bridge.Selection
public import P.Framework.TensorValuations.LabelledTensors.SubUnivNonempty

/-!
# Rational arrays with a common set of sites

A block label can be read at an arbitrary nonempty subset of the sites.
Unused copies of its alphabet are free. A stack has just one reader.
-/

@[expose] public section
open ArithmeticProofFramework Finset
noncomputable section
namespace Singmaster.Arithmetic

variable {V I R : Type} {X Y : V → Type}

def stack (u : V) (T : I → Arr X R) : Arr (fun v => X v × I) R :=
  fun z => T (z u).2 (fun v => (z v).1)

def blocks [Fintype I] [DecidableEq I] [AddCommMonoid R] (S : Finset V)
    (T : I → Arr X R) : Arr (fun v => X v × I) R :=
  fun z => ∑ i, if ∀ v ∈ S, (z v).2 = i then T i (fun v => (z v).1) else 0

theorem blocks_apply [Fintype I] [DecidableEq I] [AddCommMonoid R] {S : Finset V}
    {u : V} (hu : u ∈ S) (T : I → Arr X R) (z : ∀ v, X v × I) :
    blocks S T z =
      if ∀ v ∈ S, (z v).2 = (z u).2 then T (z u).2 (fun v => (z v).1) else 0 := by
  unfold blocks
  rw [Fintype.sum_eq_single (z u).2]
  intro i hi
  exact ite_eq_right fun he => hi (he u hu).symm

theorem blocks_ne [Fintype I] [DecidableEq I] [AddCommMonoid R] {S : Finset V}
    (hs : S.Nonempty) {T : I → Arr X R} {i : I} (ht : T i ≠ 0) : blocks S T ≠ 0 := by
  obtain ⟨u,hu⟩ := hs
  intro hz
  apply ht
  funext x
  simpa [blocks_apply hu] using congrFun hz (fun v => (x v,i))

theorem stack_ne [Zero R] (u : V) {T : I → Arr X R} {i : I} (ht : T i ≠ 0) :
    stack u T ≠ 0 := by
  intro h
  exact ht (funext fun x => congrFun h (fun v => (x v,i)))

@[simp] theorem extend_stack (u : V) (T : I → Arr X ℤ) :
    extend (stack u T) = stack u (fun i => extend (T i)) := rfl

@[simp] theorem reduce_stack (p : ℕ) (u : V) (T : I → Arr X ℤ) :
    reduce p (stack u T) = stack u (fun i => reduce p (T i)) := rfl

@[simp] theorem extend_blocks [Fintype I] [DecidableEq I] (S : Finset V) (T : I → Arr X ℤ) :
    extend (blocks S T) = blocks S (fun i => extend (T i)) := by
  funext z
  simp [extend,blocks]

@[simp] theorem reduce_blocks [Fintype I] [DecidableEq I] (p : ℕ) (S : Finset V)
    (T : I → Arr X ℤ) :
    reduce p (blocks S T) = blocks S (fun i => reduce p (T i)) := by
  funext z
  simp [reduce,blocks]

def pull (f : ∀ v, Y v → X v) (w : ∀ v, Y v → R) [Fintype V] (T : Arr X R)
    [CommMonoid R] : Arr Y R :=
  fun z => (∏ v, w v (z v)) * T (fun v => f v (z v))

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def pullK [CommRing R] [∀ v, DecidableEq (X v)] (f : ∀ v, Y v → X v) (w : ∀ v, Y v → R) :
    Kernel X Y R :=
  fun v y x => if x = f v y then w v y else 0

omit [∀ v, Fintype (Y v)] in
theorem act_pull [CommRing R] [∀ v, DecidableEq (X v)] (f : ∀ v, Y v → X v)
    (w : ∀ v, Y v → R) (T : Arr X R) : act (pullK f w) T = pull f w T := by
  funext y
  unfold act pullK pull
  rw [Fintype.sum_eq_single (fun v => f v (y v))]
  · simp
  · intro x hx
    obtain ⟨v,hv⟩ := Function.ne_iff.mp hx
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ v) (ite_eq_right hv)) _

namespace Stage

def value (s : Stage V) (T : Arr X ℚ) : ℝ :=
  s.C.F.val (labelledTensor T s.y)

variable {s : Stage V} {T : Arr X ℚ} {U : Arr Y ℚ} {W a : ℝ}

@[simp] theorem value_extend (s : Stage V) (A : Arr X ℤ) : s.value (extend A) = s.cost A := rfl

@[simp] theorem value_zero (s : Stage V) : s.value (0 : Arr X ℚ) = 0 :=
  s.C.F.toTensorValuation.zero _

theorem value_nonneg (s : Stage V) (T : Arr X ℚ) : 0 ≤ s.value T :=
  s.C.F.toTensorValuation.valueNonneg_3 _

@[simp] theorem cost_zero (s : Stage V) : s.cost (0 : Arr X ℤ) = 0 := by
  rw [← value_extend, extend_zero, value_zero]

theorem cost_nonneg (s : Stage V) (T : Arr X ℤ) : 0 ≤ s.cost T := s.value_nonneg _

theorem value_smul (s : Stage V) {c : ℚ} (hc : c ≠ 0) (T : Arr X ℚ) :
    s.value (c • T) = s.value T := s.C.F.toTensorValuation.smul hc T _

theorem value_act (s : Stage V) (K : Kernel X Y ℚ) (T : Arr X ℚ) :
    s.value (act K T) ≤ s.value T :=
  s.C.F.toTensorValuation.finrankBound ⟨K, fun _ => rfl⟩ _

theorem value_select (s : Stage V) (f : ∀ v, Y v → X v) (T : Arr X ℚ) :
    s.value (X := Y) (fun y => T fun v => f v (y v)) ≤ s.value T := by
  classical
  rw [← act_select]
  exact s.value_act _ _

theorem value_pull (s : Stage V) (f : ∀ v, Y v → X v) (w : ∀ v, Y v → ℚ) (T : Arr X ℚ) :
    s.value (pull f w T) ≤ s.value T := by
  classical
  rw [← act_pull]
  exact s.value_act _ _

theorem cost_select (s : Stage V) (f : ∀ v, Y v → X v) (T : Arr X ℤ) :
    s.cost (X := Y) (fun y => T fun v => f v (y v)) ≤ s.cost T :=
  s.value_select f (extend T)

theorem value_pair (ht : T ≠ 0) (hu : U ≠ 0) :
    s.value (pair T U) = s.value T + s.value U := s.C.F.mul T U _ ht hu

theorem value_pair_le (s : Stage V) (T : Arr X ℚ) (U : Arr Y ℚ) :
    s.value (pair T U) ≤ s.value T + s.value U :=
  s.C.F.toTensorValuation.mulLeMax T U _

theorem value_power (s : Stage V) (k : ℕ) (T : Arr X ℚ) :
    s.value (power k T) = k * s.value T := s.C.F.pow T _ k

theorem value_blocks [Fintype I] [DecidableEq I] [Nonempty I] {S : Finset V}
    (hs : S.Nonempty) (A : I → Arr X ℚ) (ha : ∀ i, A i ≠ 0 ∧ a ≤ s.value (A i)) :
    a + Flat.Vleft (fun v : S => s.y v) * Real.log (Fintype.card I) ≤
      s.value (blocks S A) := by
  have : Nonempty S := hs.to_subtype
  rw [← s.C.F.vleftIdentity]
  have hb : blocks S A = L2Point.subInProof_61 S A := by
    funext z
    unfold blocks L2Point.subInProof_61
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  rw [hb]
  exact L2Point.logLePolynomial_2 s.C.F.toTensorValuation A s.y hs ha

theorem cost_blocks [Fintype I] [DecidableEq I] [Nonempty I] {S : Finset V}
    (hs : S.Nonempty) (A : I → Arr X ℤ) (ha : ∀ i, A i ≠ 0 ∧ a ≤ s.cost (A i)) :
    a + Flat.Vleft (fun v : S => s.y v) * Real.log (Fintype.card I) ≤
      s.cost (blocks S A) := by
  rw [← value_extend, extend_blocks]
  exact value_blocks hs _ (fun i => ⟨by simpa using (ha i).1, (ha i).2⟩)

/-- Applying a weight at one site costs nothing. -/
theorem value_weight (s : Stage V) (u : V) (f : ∀ v, Y v → X v) (w : Y u → ℚ)
    (T : Arr X ℚ) :
    s.value (X := Y) (fun y => w (y u) * T (fun v => f v (y v))) ≤ s.value T := by
  let w' (v : V) (y : Y v) := if h : v = u then w (h ▸ y) else 1
  have hh (y : ∀ v, Y v) : ∏ v, w' v (y v) = w (y u) := by
    rw [Fintype.prod_eq_single u]
    · simp [w']
    · intro v hv
      simp [w', hv]
  have h := s.value_pull f w' T
  unfold pull at h
  simp only [hh] at h
  exact h

theorem cost_weight (s : Stage V) (u : V) (f : ∀ v, Y v → X v) (w : Y u → ℤ)
    (T : Arr X ℤ) :
    s.cost (X := Y) (fun y => w (y u) * T (fun v => f v (y v))) ≤ s.cost T := by
  rw [← value_extend, ← value_extend]
  unfold extend
  simp only [Int.cast_mul]
  exact s.value_weight u f (fun y => w y) (extend T)

theorem exp_stack [Fintype I] [Nonempty I] (u : V) (A : I → Arr X ℤ)
    (hg : Flat.Vleft s.y ≤ W) (hw : 0 < W) :
    Real.exp (s.cost (stack u A) / W) ≤ ∑ i, Real.exp (s.cost (A i) / W) := by
  classical
  have : Nonempty V := ⟨u⟩
  let B (i : I) : Arr (fun v => X v × I) ℚ :=
    fun z => (if (z u).2 = i then 1 else 0) * extend (A i) (fun v => (z v).1)
  have hb (i : I) : s.value (B i) ≤ s.cost (A i) :=
    s.value_weight u (fun v (z : X v × I) => z.1) (fun z => if z.2 = i then 1 else 0)
      (extend (A i))
  have he : extend (stack u A) = ∑ i, B i := by
    funext z
    unfold Arr
    rw [Finset.sum_apply]
    simp [B, extend, stack]
  rw [← value_extend, he]
  apply (s.C.F.toTensorValuation.expBound_30 univ univ_nonempty B s.y
    (by rw [s.C.F.vleftIdentity]; exact hg) hw).trans
  exact sum_le_sum fun i _ => Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (hb i) hw.le)

theorem cost_substack {J : Type} [Fintype I] [Fintype J]
    (s : Stage V) (u : V) (A : I → Arr X ℤ) (f : J → I) :
    s.cost (stack u (fun i => A (f i))) ≤ s.cost (stack u A) :=
  s.cost_select (fun v (x : X v × J) => (x.1,f x.2)) (stack u A)

theorem cost_one_stack {I : Type} [Fintype I] [Nonempty I] (s : Stage V) (u : V) (T : Arr X ℤ) :
    s.cost (stack u (fun _ : I => T)) = s.cost T :=
  le_antisymm (s.cost_select (fun v (x : X v × I) => x.1) T)
    (s.cost_select (fun v (x : X v) => (x,Classical.arbitrary I))
      (stack u (fun _ : I => T)))

end Stage
end Singmaster.Arithmetic
