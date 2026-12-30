module

public import Bridge.Test
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.RangeEqMax
public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat
public import P.Framework.TensorValuations.LabelSpaceGeometry.FlatHG

/-!
# A rectangle, a test position and their midpoint placements

The final three sites are used only for interpolation. The ordinary
diagonal and the position selector live on smaller subsets.
-/

@[expose] public section
open ArithmeticProofFramework ArithmeticProofFramework.FlatRealization Finset Real
noncomputable section
namespace Singmaster.Arithmetic

inductive Site where
  | a | u | l | m | r | t | z | v | w
  deriving DecidableEq

namespace Site
instance : Fintype Site := ⟨{a,u,l,m,r,t,z,v,w}, by intro i; cases i <;> simp⟩
instance : Nonempty Site := ⟨a⟩

theorem count : Fintype.card Site = 9 := by decide

def ordinary : Finset Site := {u,l,m,r,t}
def active : Finset Site := {a,u,l,m,r,t}
def readers : Finset Site := {a,m,t}

def y (G τ : ℝ) : Site → EuclideanPlane
  | a => !₂[-1, 0]
  | u => !₂[0, 0]
  | l => !₂[0, τ]
  | m => !₂[1, τ]
  | r => !₂[1+G, τ]
  | t => !₂[1+G, 0]
  | z => !₂[2, 0]
  | v => !₂[2+2*G, 0]
  | w => !₂[0, 2*τ]

def stage (C : LiouvilleFlatCertificate) (G τ : ℝ) : Stage Site where
  C := C
  y := y G τ
  ord i := Fintype.equivFin Site i
  inj := Fin.val_injective.comp (Fintype.equivFin Site).injective

def width (G τ : ℝ) (S : Finset Site) := Flat.Vleft (fun i : S => y G τ i)

def W (G τ : ℝ) := Flat.Vleft (y G τ) + 1

variable (C : LiouvilleFlatCertificate) {G τ : ℝ}

theorem W_pos (G τ : ℝ) : 0 < W G τ := by
  unfold W
  linarith [vleftNonneg (y G τ)]

theorem stage_le (C : LiouvilleFlatCertificate) (G τ : ℝ) :
    Flat.Vleft (stage C G τ).y ≤ W G τ := le_add_of_nonneg_right zero_le_one

theorem width_le (G τ : ℝ) (S : Finset Site) : width G τ S ≤ W G τ :=
  (vleftBound (fun i : S => y G τ i) (y G τ) fun i =>
    subset_convexHull ℝ _ (Set.mem_range_self i.1)).trans
    (le_add_of_nonneg_right zero_le_one)

theorem width_nonneg (G τ : ℝ) (S : Finset Site) : 0 ≤ width G τ S := vleftNonneg _

theorem half {i j k : Site}
    (h : y G τ j = (1/2:ℝ) • (y G τ i + y G τ k)) :
    (stage C G τ).Half i j k := by
  have hl : y G τ i - y G τ j = (1/2:ℝ) • (y G τ i - y G τ k) := by
    rw [h]; module
  have hr : y G τ j - y G τ k = (1/2:ℝ) • (y G τ i - y G τ k) := by
    rw [h]; module
  constructor <;> simp only [stage,dist_eq_norm,hl,hr,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)] <;> ring

def frame (C : LiouvilleFlatCertificate) (G τ : ℝ) : (stage C G τ).Frame where
  u := u
  z := z
  v := v
  w := w
  l := l
  m := m
  r := r
  t := t
  ht := half C (by ext i; fin_cases i <;> simp [y]; ring)
  hl := half C (by ext i; fin_cases i <;> simp [y])
  hm := half C (by ext i; fin_cases i <;> simp [y])
  hr := half C (by ext i; fin_cases i <;> simp [y]; ring)

theorem between (x u y v : ℝ) :
    dist (!₂[x,u] : EuclideanPlane) !₂[y,v] = √((y-x)^2+(v-u)^2) := by
  rw [dist_eq_norm,SinCosTheory.normEqPow]
  congr 1
  simp
  ring

theorem flat (x u y : ℝ) (h : x ≤ y) :
    dist (!₂[x,u] : EuclideanPlane) !₂[y,u] = y-x := by
  rw [between,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,sqrt_sq (sub_nonneg.mpr h)]

theorem rise (x u v : ℝ) (h : u ≤ v) :
    dist (!₂[x,u] : EuclideanPlane) !₂[x,v] = v-u := by
  rw [between,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,sqrt_sq (sub_nonneg.mpr h)]

theorem au : dist (y G τ a) (y G τ u) = 1 := by
  simp only [y,flat _ _ _ (by norm_num : (-1:ℝ) ≤ 0)]
  ring

theorem at_dist (hG : 0 ≤ G) : dist (y G τ a) (y G τ t) = 2+G := by
  unfold y
  rw [flat _ _ _ (by linarith)]
  ring

theorem al : dist (y G τ a) (y G τ l) = √(1+τ^2) := by simp [y,between]

theorem am : dist (y G τ a) (y G τ m) = √(4+τ^2) := by norm_num [y,between]

theorem lm : dist (y G τ l) (y G τ m) = 1 := by
  unfold y
  rw [flat _ _ _ (by norm_num),sub_zero]

theorem mt : dist (y G τ m) (y G τ t) = √(G^2+τ^2) := by simp [y,between]

theorem uz : dist (y G τ u) (y G τ z) = 2 := by
  unfold y
  rw [flat _ _ _ (by norm_num),sub_zero]

theorem zv (hG : 0 ≤ G) : dist (y G τ z) (y G τ v) = 2*G := by
  unfold y
  rw [flat _ _ _ (by linarith)]
  ring

theorem uw (ht : 0 ≤ τ) : dist (y G τ u) (y G τ w) = 2*τ := by
  unfold y
  rw [rise _ _ _ (by linarith),sub_zero]

theorem width_readers (hG : 0 ≤ G) :
    width G τ readers = (√(4+τ^2)+√(G^2+τ^2)+(2+G))/2 := by
  let f := ![y G τ a, y G τ m, y G τ t]
  have hh : Set.range (fun i : readers => y G τ i) = Set.range f := by
    ext x
    constructor
    · rintro ⟨⟨i,hi⟩,rfl⟩
      simp [readers] at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact ⟨⟨a,by decide⟩,rfl⟩
      · exact ⟨⟨m,by decide⟩,rfl⟩
      · exact ⟨⟨t,by decide⟩,rfl⟩
  unfold width
  rw [vleftIdentity_2 _ _ hh]
  unfold f
  rw [vleftEqDist_2,am,mt,dist_comm,at_dist hG]

theorem width_ordinary (hG : 0 ≤ G) (ht : 0 ≤ τ) :
    1+G+τ ≤ width G τ ordinary := by
  let f := ![y G τ u, y G τ t, y G τ l, y G τ r]
  have hm : Flat.Vleft f ≤ width G τ ordinary := by
    apply vleftBound
    intro i
    apply subset_convexHull
    fin_cases i
    · exact ⟨⟨u,by decide⟩,rfl⟩
    · exact ⟨⟨t,by decide⟩,rfl⟩
    · exact ⟨⟨l,by decide⟩,rfl⟩
    · exact ⟨⟨r,by decide⟩,rfl⟩
  apply le_trans _ hm
  unfold f y
  rw [vleftEqPow (by linarith) (by linarith) ht]
  simp [sqrt_sq ht]
  linarith

def around : ℕ → Site
  | 0 => a
  | 1 => u
  | 2 => t
  | 3 => r
  | 4 => m
  | _ => l

theorem width_active (hG : 0 ≤ G) (ht : 0 ≤ τ) :
    width G τ active ≤ (1+(1+G)+τ+G+1+√(1+τ^2))/2 := by
  obtain ⟨F⟩ := certificate
  let f (i : ℕ) := y G τ (around i)
  have hh : width G τ active ≤ Flat.Vleft (fun i : Fin 6 => f i) := by
    apply vleftBound
    rintro ⟨i,hi⟩
    apply subset_convexHull
    simp [active] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨2,rfl⟩
  have he := F.F.addLeRange_3 5 f
  rw [F.F.vleftIdentity] at he
  have hut : dist (y G τ u) (y G τ t) = 1+G := by
    unfold y
    rw [flat _ _ _ (by linarith),sub_zero]
  have htr : dist (y G τ t) (y G τ r) = τ := by
    unfold y
    rw [rise _ _ _ ht,sub_zero]
  have hmr : dist (y G τ m) (y G τ r) = G := by
    unfold y
    rw [flat _ _ _ (by linarith)]
    ring
  have htour : (∑ i ∈ range 5, dist (f i) (f (i+1))) + dist (f 5) (f 0) =
      1+(1+G)+τ+G+1+√(1+τ^2) := by
    simp only [sum_range_succ, sum_range_zero,zero_add]
    change dist (y G τ a) (y G τ u) + dist (y G τ u) (y G τ t) +
      dist (y G τ t) (y G τ r) + dist (y G τ r) (y G τ m) +
      dist (y G τ m) (y G τ l) + dist (y G τ l) (y G τ a) = _
    rw [au,hut,htr,dist_comm _ (y G τ m),hmr,dist_comm _ (y G τ l),lm,dist_comm _ (y G τ a),al]
  rw [htour] at he
  exact hh.trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by rw [mul_comm]; exact he))

theorem cost_midpoint {X : Site → Type} [∀ i, Fintype (X i)] (T : Arr X ℤ) (G τ : ℝ) :
    2*(stage C G 0).cost T ≤ (stage C G τ).cost T + (stage C G (-τ)).cost T := by
  have he : (1/2:ℝ) • y G τ + (1/2:ℝ) • y G (-τ) = y G 0 := by
    ext i j
    cases i <;> fin_cases j <;> simp [y] <;> ring
  have h := (C.F.polynomialGt (extend T)).2 (Set.mem_univ (y G τ)) (Set.mem_univ (y G (-τ)))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [he,smul_eq_mul,smul_eq_mul] at h
  simp only [Stage.cost,stage]
  linarith

end Site
end Singmaster.Arithmetic
