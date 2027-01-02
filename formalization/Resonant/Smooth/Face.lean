module
public import Resonant.Smooth.Series

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
open Blocks


structure Face (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] where
  L : A →L[ℝ] ℝ
  axis : A
  one : L axis = 1

namespace Face
variable (H : Face A)

def pos := {x | 0 < H.L x}
def neg := {x | H.L x < 0}
def above := {x | 0 ≤ H.L x}
def below := {x | H.L x ≤ 0}

lemma pos_open : IsOpen H.pos := isOpen_lt continuous_const H.L.continuous
lemma neg_open : IsOpen H.neg := isOpen_lt H.L.continuous continuous_const
lemma pos_convex : Convex ℝ H.pos := convex_halfSpace_gt H.L.isLinear 0
lemma neg_convex : Convex ℝ H.neg := convex_halfSpace_lt H.L.isLinear 0
lemma above_closed : IsClosed H.above := isClosed_le continuous_const H.L.continuous
lemma below_closed : IsClosed H.below := isClosed_le H.L.continuous continuous_const

lemma cover : H.above ∪ H.below = univ := eq_univ_of_forall fun x => le_total (0:ℝ) (H.L x)

lemma cl_pos : closure H.pos = H.above := by
  refine Subset.antisymm (closure_minimal (fun _ h => le_of_lt (show 0 < H.L _ from h)) H.above_closed) ?_
  intro x hx
  have ht : Tendsto (fun t : ℝ => x + t • H.axis) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x+t • H.axis) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < H.L (x+t • H.axis)
  rw [map_add,map_smul,smul_eq_mul,H.one,mul_one]
  exact add_pos_of_nonneg_of_pos hx ht

lemma cl_neg : closure H.neg = H.below := by
  refine Subset.antisymm (closure_minimal (fun _ h => le_of_lt (show H.L _ < 0 from h)) H.below_closed) ?_
  intro x hx
  have ht : Tendsto (fun t : ℝ => x + t • H.axis) (𝓝[<] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x+t • H.axis) by fun_prop).continuousWithinAt
      (x := 0) (s := Iio 0) |>.tendsto
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  change H.L (x+t • H.axis) < 0
  rw [map_add,map_smul,smul_eq_mul,H.one,mul_one]
  exact add_neg_of_nonpos_of_neg hx ht

lemma unique : UniqueDiffOn ℝ H.above :=
  uniqueDiffOn_convex (convex_halfSpace_ge H.L.isLinear 0)
    ⟨H.axis,mem_interior_iff_mem_nhds.mpr (mem_of_superset
      (H.pos_open.mem_nhds (show H.axis ∈ H.pos from show 0 < H.L H.axis by rw [H.one]; exact zero_lt_one))
        (fun _ h => le_of_lt (show 0 < H.L _ from h)))⟩

def vert : A →L[ℝ] A := H.L.smulRight H.axis
def hor : A →L[ℝ] A := ContinuousLinearMap.id ℝ A - H.vert
def T (i : Index) := H.hor + rate i • H.vert

lemma T_apply (i : Index) (x) : H.T i x = H.hor x + rate i • H.vert x := rfl
lemma T_L (i : Index) (x) : H.L (H.T i x) = rate i * H.L x := by
  simp [T,hor,vert,H.one]
lemma T_seam (i : Index) {x : A} (hx : H.L x = 0) : H.T i x = x := by
  simp [T,hor,vert,hx]
lemma maps (i : Index) : MapsTo (H.T i) H.below H.above := by
  intro x hx
  change 0 ≤ H.L (H.T i x)
  rw [T_L]
  exact mul_nonneg_of_nonpos_of_nonpos (rate_neg i).le hx
lemma inner_maps (i : Index) : MapsTo (H.T i) H.neg H.pos := by
  intro x hx
  change 0 < H.L (H.T i x)
  rw [T_L]
  exact mul_pos_of_neg_of_neg (rate_neg i) hx

end Face

end Corner.Up

