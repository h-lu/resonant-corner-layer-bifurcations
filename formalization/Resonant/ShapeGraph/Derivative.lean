module
public import Resonant.ShapeGraph.Local

@[expose] public noncomputable section
namespace Corner.ShapeGraph
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : ℝ → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers
variable {K : Set ℝ} {H : Line} {U : ℝ → Levels} {Y : ℝ → Cylinder}
  {W : ℝ → Traveling} {P : Revolution} {σ τ : Bool} {l k d q : ℕ} {z u w : ℝ}
variable {J D : Set ℝ}


lemma gradient {s : Set ℝ} (hs : s ∈ 𝓝 x) (hf : HasDerivAt f w x)
    (hb : ∀ y ∈ s, |f y - f x| ≤ C * |y-x|) : |w| ≤ C := by
  refine le_of_tendsto hf.tendsto_slope.abs ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hs,eventually_mem_nhdsWithin] with y hy hn
  rw [slope_def_field,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn))]
  exact hb y hy

def rate (A : ℝ) (n m : ℕ) (x h w : ℝ) :=
  2*(w/h)*(mainTerm A n m x h + A) + 2*(h*x*n)^2/x

lemma along (_hp : 0 < x) (hh : 0 < H x) (hd : DifferentiableAt ℝ H x) :
    HasDerivAt (fun y => mainTerm A n m y (H y))
      (rate A n m x (H x) (deriv H x)) x := by
  have h := hd.hasDerivAt
  have he := ((((h.mul (hasDerivAt_id' x)).mul_const (n:ℝ)).pow 2).add
    ((h.mul_const (m:ℝ)).pow 2)).sub_const A
  convert he using 1
  · rfl
  unfold rate mainTerm
  norm_num
  field_simp
  ring

def constant (A a b C : ℝ) := b/(2*A)*(21*C/a + 2*(10/a)*C)

lemma estimate (hA : 0 < A) (ha : 0 < a) (hx : x ∈ Icc a b) (hh : 0 < h)
    (hw : |w| ≤ 10*h/a) (he : |mainTerm A n m x h| ≤ C*h^2)
    (hs : |rate A n m x h w| ≤ 21*C/a*h^2) :
    |x*w/h + (h*x*n)^2/A| ≤ constant A a b C*h^2 := by
  have hp := ha.trans_le hx.1
  have hu : |w/h| ≤ 10/a := by
    rw [abs_div,abs_of_pos hh,div_le_iff₀ hh]
    exact hw.trans_eq (by ring)
  have hv : |2*(w/h)*mainTerm A n m x h| ≤ 2*(10/a)*(C*h^2) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
  have ht : x*w/h + (h*x*n)^2/A =
      x/(2*A) * (rate A n m x h w - 2*(w/h)*mainTerm A n m x h) := by
    unfold rate
    field_simp
    ring
  have hb := hp.trans_le hx.2
  rw [ht,abs_mul,abs_of_pos (by positivity : 0 < x/(2*A))]
  exact (mul_le_mul (div_le_div_of_nonneg_right hx.2 (by positivity : 0 ≤ 2*A))
    ((abs_sub ..).trans (add_le_add hs hv)) (abs_nonneg _) (by positivity)).trans_eq
      (by unfold constant; ring)


end Corner.ShapeGraph
