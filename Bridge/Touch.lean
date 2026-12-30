module

public import Bridge.Rest

/-!
# Testing a single position

At the two ends of the wire, record the tested position. At all other
sites the operator is independent of it. Both the position and the
ordinary wire index can therefore be carried on the same edge.
-/

@[expose] public section
open ArithmeticProofFramework Finset
noncomputable section
namespace Singmaster.Arithmetic

variable {V R B D : Type} {X : V → Type} {m : ℕ}
    [DecidableEq V] [CommRing R] [∀ v, DecidableEq (X v)]

abbrev PacketAt (X : V → Type) (B : Type) := fun v => X v × B
abbrev Out (X : V → Type) (m : ℕ) (B : Type) := PacketAt (Tagged m X) B

def item (i : Fin m) (v : V) (y : Out X m B v) : PacketAt X B v :=
  (y.1.1 i, y.2)

def touch (a t : V) (i : Fin m) (K : Kernel X (PacketAt X B) R) :
    Kernel (Tagged m X) (Out X m B) R :=
  fun v y x =>
    if ((v = a ∨ v = t) → y.1.2 = i) ∧ x = insertSlot i v (x.1 i,y.1) then
      K v (item i v y) (x.1 i)
    else 0

def LocalPair (a t : V) (K : D → Kernel X (PacketAt X B) R) : Prop :=
  ∀ v ∉ ({a,t} : Finset V), ∀ d y x, K d v y x = if x = y.1 then 1 else 0

theorem LocalPair.off {a t : V} {K : D → Kernel X (PacketAt X B) R}
    (h : LocalPair a t K) (v : V) (hv : v ∉ ({a,t} : Finset V))
    (i : Fin m) (d : D) (y : Out X m B v) (x : Tagged m X v) :
    touch a t i (K d) v y x = if x = y.1 then 1 else 0 := by
  unfold touch
  rw [h v hv]
  have hn : ¬ (v = a ∨ v = t) := by simpa using hv
  by_cases he : x = y.1
  · simp [he,hn,insertSlot,item,Function.update_eq_self]
  rw [ite_eq_right he]
  split
  · rename_i h'
    apply ite_eq_right
    intro hx
    apply he
    rw [h'.2]
    change x.1 i = y.1.1 i at hx
    simp [insertSlot,hx]
  · rfl

variable [Fintype V] [∀ v, Fintype (X v)]

theorem act_touch (a t : V) (i : Fin m) (K : Kernel X (PacketAt X B) R)
    (T : Arr (Tagged m X) R) (y : ∀ v, Out X m B v) :
    act (touch a t i K) T y =
      (if (y a).1.2 = i ∧ (y t).1.2 = i then
        ∑ x : ∀ v, X v, (∏ v, K v (item i v (y v)) (x v)) *
          T (fun v => insertSlot i v (x v,(y v).1)) else 0) := by
  classical
  let f (x : ∀ v, X v) (v : V) := insertSlot i v (x v,(y v).1)
  have hxi (x : ∀ v, X v) (v : V) : (f x v).1 i = x v := by simp [f,insertSlot]
  have hinj : Function.Injective f := by
    intro x x' h
    funext v
    rw [← hxi x v, ← hxi x' v, h]
  unfold act
  rw [← sum_subset (show univ.image f ⊆ univ from subset_univ _) ?_,sum_image hinj.injOn]
  · split
    · rename_i h
      refine sum_congr rfl fun x _ => ?_
      refine congrArg (fun c => c * T (f x)) (prod_congr rfl fun v _ => ?_)
      have hv : (v = a ∨ v = t) → (y v).1.2 = i := by
        rintro (rfl | rfl)
        · exact h.1
        · exact h.2
      unfold touch
      rw [hxi,ite_eq_left ⟨hv,rfl⟩]
    · rename_i h
      apply sum_eq_zero
      intro x _
      apply mul_eq_zero_of_left
      by_cases ha : (y a).1.2 = i
      · exact prod_eq_zero (mem_univ t) (ite_eq_right fun ht => h ⟨ha,ht.1 (Or.inr rfl)⟩)
      · exact prod_eq_zero (mem_univ a) (ite_eq_right fun ht => ha (ht.1 (Or.inl rfl)))
  · intro z _ hz
    have hne : z ≠ f (fun v => (z v).1 i) :=
      fun he => hz (mem_image.mpr ⟨_,mem_univ _,he.symm⟩)
    obtain ⟨v,hv⟩ := Function.ne_iff.mp hne
    apply mul_eq_zero_of_left
    exact prod_eq_zero (mem_univ v) (ite_eq_right fun he => hv he.2)

omit [Fintype V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [DecidableEq V] in
theorem marked_insert (u : V) (C U : Arr X R) (i : Fin m)
    (z : ∀ v, Tagged m X v) (x : ∀ v, X v) :
    marked m u C U (fun v => insertSlot i v (x v,z v)) =
      C x * rest u C U i true z + U x * rest u C U i false z := by
  unfold marked stack insertSlot pattern rest
  rw [← mul_prod_erase _ _ (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, (if j = (z u).2 then C else U)
      (fun v => Function.update (z v).1 i (x v) j)) =
      ∏ j ∈ univ.erase i, (if j = (z u).2 then C else U) (fun v => (z v).1 j) := by
    apply prod_congr rfl
    intro j hj
    simp only [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he]
  by_cases hi : (z u).2 = i
  · simp [hi]
  · simp [hi,Ne.symm hi]

def put (a t : V) (i : Fin m) (F : Arr (PacketAt X B) R) (G : Arr (Tagged m X) R) :
    Arr (Out X m B) R :=
  fun z => if (z a).1.2 = i ∧ (z t).1.2 = i then
    F (fun v => item i v (z v)) * G (fun v => (z v).1) else 0

theorem touch_marked (a t u : V) (i : Fin m) (K : Kernel X (PacketAt X B) R)
    (C U : Arr X R) :
    act (touch a t i K) (marked m u C U) =
      put a t i (act K C) (rest u C U i true) +
      put a t i (act K U) (rest u C U i false) := by
  funext y
  rw [act_touch,Pi.add_apply]
  unfold put
  split
  · simp_rw [marked_insert u C U i (fun v => (y v).1),mul_add,← mul_assoc]
    rw [sum_add_distrib,← sum_mul,← sum_mul]
    rfl
  · simp

variable [Fintype D]

def operate (K : D → Kernel X (PacketAt X B) R) (T : Arr X R) :
    Arr (PacketAt X B) R := ∑ d, act (K d) T

def tested (a t : V) (K : D → Kernel X (PacketAt X B) R) (T : Arr (Tagged m X) R) :
    Arr (Out X m B) R :=
  ∑ r : Fin m × D, act (touch a t r.1 (K r.2)) T

def branch (a t u : V) (m : ℕ) (C U : Arr X R) (b : Bool) (F : Arr (PacketAt X B) R) :
    Arr (Out X m B) R :=
  ∑ i, put a t i F (rest u C U i b)

omit [∀ v, DecidableEq (X v)] in
theorem sum_put (a t : V) (i : Fin m) (K : D → Kernel X (PacketAt X B) R)
    (T : Arr X R) (G : Arr (Tagged m X) R) :
    (∑ d, put a t i (act (K d) T) G) = put a t i (operate K T) G := by
  funext z
  unfold Arr operate
  rw [Finset.sum_apply]
  unfold put
  rw [Finset.sum_apply]
  split
  · rw [sum_mul]
  · exact sum_const_zero

theorem tested_marked (a t u : V) (K : D → Kernel X (PacketAt X B) R)
    (C U : Arr X R) (m : ℕ) :
    tested a t K (marked m u C U) =
      branch a t u m C U true (operate K C) + branch a t u m C U false (operate K U) := by
  unfold tested
  rw [Fintype.sum_prod_type]
  simp_rw [touch_marked,sum_add_distrib,sum_put]
  rfl

omit [Fintype V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [DecidableEq V] in
theorem branch_sub (a t u : V) (m : ℕ) (C U : Arr X R) (b : Bool)
    (F G : Arr (PacketAt X B) R) :
    branch a t u m C U b (F-G) = branch a t u m C U b F - branch a t u m C U b G := by
  unfold branch
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  funext z
  simp only [Pi.sub_apply,put]
  split <;> simp [sub_mul]

omit [Fintype V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
theorem branch_ideal (a t u : V) (m : ℕ) (C U : Arr X R) (G : Arr (fun _ : V => B) R) :
    branch a t u m C U true (pair C G) =
       pair (ideal m {a,u,t} C U) G := by
  funext z
  unfold branch Arr
  rw [Finset.sum_apply,Fintype.sum_eq_single (z u).1.2]
  · unfold put pair ideal
    rw [blocks_apply (show u ∈ ({a,u,t} : Finset V) by simp)]
    simp only [forall_mem_insert,mem_singleton,forall_eq,true_and,rest,decide_eq_true_eq,ite_true]
    rw [pattern_split]
    have he : (∏ j ∈ univ.erase (z u).1.2,
        (if j = (z u).1.2 then C else U) (fun v => (z v).1.1 j)) =
        ∏ j ∈ univ.erase (z u).1.2, U (fun v => (z v).1.1 j) :=
      prod_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1]
    by_cases h : (z a).1.2 = (z u).1.2 ∧ (z t).1.2 = (z u).1.2 <;>
      simp [h,item,he,mul_right_comm]
  · intro i hi
    simp [put,rest,Ne.symm hi]

theorem decomposition (a t u : V) (m : ℕ) (K : D → Kernel X (PacketAt X B) R)
    (C U : Arr X R) (G : Arr (fun _ : V => B) R) :
    pair (ideal m {a,u,t} C U) G =
      tested a t K (marked m u C U) -
        branch a t u m C U true (operate K C - pair C G) -
        branch a t u m C U false (operate K U) := by
  rw [tested_marked,branch_sub,branch_ideal]
  abel

namespace Stage
variable {s : Stage V} [Fintype B] {p : ℕ} [NeZero p] {a t : V}

theorem Upper.tested {K : D → Kernel X (PacketAt X B) (ZMod p)}
    {T : Arr (Tagged m X) (ZMod p)} {x : ℝ} (h : s.Upper T x)
    (i : Fin m) (d : D) (hk : LocalPair a t K) :
    s.Upper (tested a t K T)
      (x + dist (s.y a) (s.y t) * (Real.log m + Real.log (Fintype.card D))) := by
  classical
  have : Nonempty D := ⟨d⟩
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have ha := h.link a t (i,d) (fun r => touch a t r.1 (K r.2)) (by
    intro v hv r
    funext y z
    exact (hk.off v hv r.1 r.2 y z).trans (hk.off v hv i d y z).symm)
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)] at ha
  exact ha

end Stage
end Singmaster.Arithmetic
